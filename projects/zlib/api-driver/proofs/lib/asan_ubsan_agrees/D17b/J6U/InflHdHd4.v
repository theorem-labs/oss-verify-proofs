(*           (E13 remainder,           's piece of                  ): HEAD with a gz_header, from + 0x1060: the odd
   wrap's zlib header (hdz_B = E12's InflA_Head3.head_B_sim: the three BAD exits, then InflHdHd3.hdz_ok) and the even
   wrap's BAD (hdz_bad0 = E12's InflGzHd1.hd_bad0_ok), each started at + 0x1060 with the memory abstract. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import IS6 InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflA_Head3 InflGzHd1 InflHdHd2 InflHdHd3.
Import InflA_Head3.InflA_Head1. Import InflA_Head3.InflA_Head2. Import InflA_Head3.InflA_Head2c.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                LiaTuning cleanup pass off in this file *)
Local Ltac hide_lia H := let T := type of H in change (@id Prop T) in H.   (*                a hypothesis lia does not read *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section HdzSec.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_fixa HF :=
    let X := fresh in pose proof HF as X; unfold LFIXa, INF_FRAME in X;
    destruct X as (G2 & G27 & G8 & G1 & G3 & G4).
  Ltac open_hje HJ :=
    let X := fresh in pose proof HJ as X; unfold HJE in X;
    destruct X as (HF & G9 & G22 & G14 & G19 & G26 & G12); open_fixa HF.

  Lemma hdz_B : forall s c r1 R M,
    is_mode s = HEAD -> (is_wrap s = 1 \/ is_wrap s = 3 \/ is_wrap s = 5 \/ is_wrap s = 7) -> (is_wbits s = 0 \/ 8 <= is_wbits s <= 23) ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> HJE v (is_wrap s) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> CINV (cv_NI v) (cv_NO v) c -> 16 <= ir_bits r1 ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1054))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r1) M (head_B (mkW s c r1)) R' M' pc'.
  Proof.
    intros s c r1 R M Hmode Hw Hwb HM HRC HX HJ RI CI Hb16. open_hje HJ.
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. open_rinv RI. open_cinv CI. open_frame Mfr. unfold mapped in *.
    assert (Hwb24 : 0 <= is_wbits s < 24) by (clear - Hwb; lia).
    change (@id Prop (is_wbits s = 0 \/ 8 <= is_wbits s <= 23)) in Hwb.
    assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (is6_wbits_h _ _ _ _ Msc) as C56.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Hw; lia). assert (Hw1 : (Z.land (is_wrap s) 1 =? 0) = false) by (clear - Hw; destruct Hw as [-> | [-> | [-> | ->]]]; reflexivity).
    (*                the wrap / havedict disjunctions and the call-record facts hidden from lia (destruct / exact still see them) *)
    hide_lia Hw. hide_lia Xhd.
    hide_lia Cni0. hide_lia Cai0. hide_lia Cnai. hide_lia Cno0. hide_lia Cao0. hide_lia Cnao.
    hide_lia Cti. hide_lia Cto. hide_lia Cad. hide_lia Cdt. hide_lia Xmsg. hide_lia Xret.
    pose proof (mod31_cell M Mrod : cell s6u_segs M (0 + AddrU.a_inflate_10) 8 595056260442243601) as Crod.
    unfold head_B. cbn [w_s w_c w_r].
    assert (Hhx : 0 <= hx (ir_hold r1) < 2 ^ 57).
    { unfold hx. pose proof (Z.mod_pos_bound (ir_hold r1) (2 ^ 8) ltac:(lia)).
      assert (0 <= ir_hold r1 / 2 ^ 8 < 2 ^ 56) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]). lia. }
    assert (Hq4 : 0 <= ir_hold r1 / 2 ^ 4 < 2 ^ 60) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (Hm4 : 0 <= (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 < 16) by (apply Z.mod_pos_bound; lia).
    assert (Hm4' : 0 <= ir_hold r1 mod 2 ^ 4 < 16) by (apply Z.mod_pos_bound; lia).
    rewrite <- mod31_magic by (clear - Hhx; lia).
    rewrite <- (hx_exec (ir_hold r1)) by exact Rhold64. rewrite <- inv31_exec. unfold INV31X, MOD31_MAGIC.
    destruct (Z.ltb_spec ((((ir_hold r1 * 2 ^ 56) mod 2 ^ 64 / 2 ^ 48 + ir_hold r1 / 2 ^ 8) * -38083600668303590433) mod 2 ^ 64) 595056260442243601) as [DV|NDV]; cbn [negb].
    2:{ (* [comment removed for export] *)
      arm_symexP hje_pins ilS 40%nat [false; true] [RVal (EVar 35%nat); RVal (ELit 595056260442243601)]
        [(14, EVar 45%nat)] [(45%nat, 8)] v r1 [is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1054))) M s6u_rom) R' HR' Hfr Hms.
      all: try wrap_brc Hw.
      all: try arm_side.
      all: match goal with |- ?G => idtac "LEFT1" G end.
      set (M1 := wbytes M (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrU.a_inflate_11)) in *.
      set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209)) in *.
      set (c' := icset_msg c MSG_incorrect_header_check).
      assert (HM1 : LMEM v (mkW s c' r1) M1) by (exact (LMEM_store_msg v C s c r1 M MSG_incorrect_header_check HM Hput)).
      assert (HM2 : LMEM v (mkW (iset_mode s BAD) c' r1) M2).
      { apply (LMEM_store_scalar v C s c' r1 _ M1 8 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_mode_h M1 (cv_S v) _ s BAD (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      pose proof (icset_msg_facts c MSG_incorrect_header_check) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
      arm_disp C HM2 Hfr R2 Hms2 G26' Hfr2.
      exists R2, M2, (arm6_pc (is_mode (iset_mode s BAD))). split; [eapply msteps_trans; [| exact Hms2]; subst M2 M1; by_run Hms|].
      cbn [arm_post]. split; [reflexivity|]. split; [| split; [apply same_blocks_mode |]].
      + split; [exact HM2|]. split; [subst M2 M1; retc_tower C HRC|]. split.
        * unfold LX; cbn [w_s w_c w_r]. subst c'. rewrite E11. replace (is_wrap (iset_mode s BAD)) with (is_wrap s) by (destruct s; reflexivity).
          replace (is_wbits (iset_mode s BAD)) with (is_wbits s) by (destruct s; reflexivity). replace (is_flags (iset_mode s BAD)) with (is_flags s) by (destruct s; reflexivity).
          replace (is_mode (iset_mode s BAD)) with BAD by (destruct s; reflexivity).
          replace (is_havedict (iset_mode s BAD)) with (is_havedict s) by (destruct s; reflexivity).
          refine (conj Xwrap (conj (lxwb_to _ _ _ _ Xwbits (fun _ => or_intror eq_refl)) (conj _ (conj _ (conj Xin (conj Xret (conj _ (conj Xhd (conj _ _))))))))); [live_mode_tac | | unfold MSG_incorrect_header_check; lia | bk_side | fg_side].
          destruct Xflags as [X0 | [(X1 & _ & XO) | [(_ & Xr0) | Xg4]]]; [left; exact X0 | right; left | exfalso; destruct Hw as [E|[E|[E|E]]]; rewrite E in Xr0; discriminate Xr0
          | right; right; right; exact Xg4].
          split; [exact X1|]. split; [right; reflexivity | exact XO].
        * symex_reg HR' (19%bv : reg) as G18'. symex_reg HR' (26%bv : reg) as G25'. symex_reg HR' (23%bv : reg) as G24'.
          unfold LREG_arm, LVARS; cbn [w_r]. split; [lfix_close2 Hfr2 Hfr HR'|]. split; [| intros _; exact G26'].
          regs_via2 Hfr2 Hfr; first [exact G18' | exact G25' | exact G24' | match goal with |- ?G => idtac "REG1 LEFT" G end].
      + subst M2 M1.
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia]. }
    destruct (Z.eqb_spec (ir_hold r1 mod 2 ^ 4) 8) as [M8|M8]; cbn [negb].
    2:{ (* [comment removed for export] *)
      arm_symexP hje_pins ilS 50%nat [false; false; true]
        [RVal (EVar 35%nat); RVal (ELit 595056260442243601); RVal (ELit 16209); RVal (EVar 35%nat)]
        [(14, EVar 45%nat)] [(45%nat, 8)] v r1 [is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1054))) M s6u_rom) R' HR' Hfr Hms.
      all: try wrap_brc Hw.
      all: try arm_side.
      all: match goal with |- ?G => idtac "LEFT2" G end.
      set (M1 := wbytes M (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrU.a_inflate_6)) in *.
      set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209)) in *.
      set (c' := icset_msg c MSG_unknown_compression_method).
      assert (HM1 : LMEM v (mkW s c' r1) M1) by (exact (LMEM_store_msg v C s c r1 M MSG_unknown_compression_method HM Hput)).
      assert (HM2 : LMEM v (mkW (iset_mode s BAD) c' r1) M2).
      { apply (LMEM_store_scalar v C s c' r1 _ M1 8 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_mode_h M1 (cv_S v) _ s BAD (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      pose proof (icset_msg_facts c MSG_unknown_compression_method) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
      arm_disp C HM2 Hfr R2 Hms2 G26' Hfr2.
      exists R2, M2, (arm6_pc (is_mode (iset_mode s BAD))). split; [eapply msteps_trans; [| exact Hms2]; subst M2 M1; by_run Hms|].
      cbn [arm_post]. split; [reflexivity|]. split; [| split; [apply same_blocks_mode |]].
      + split; [exact HM2|]. split; [subst M2 M1; retc_tower C HRC|]. split.
        * unfold LX; cbn [w_s w_c w_r]. subst c'. rewrite E11. replace (is_wrap (iset_mode s BAD)) with (is_wrap s) by (destruct s; reflexivity).
          replace (is_wbits (iset_mode s BAD)) with (is_wbits s) by (destruct s; reflexivity). replace (is_flags (iset_mode s BAD)) with (is_flags s) by (destruct s; reflexivity).
          replace (is_mode (iset_mode s BAD)) with BAD by (destruct s; reflexivity).
          replace (is_havedict (iset_mode s BAD)) with (is_havedict s) by (destruct s; reflexivity).
          refine (conj Xwrap (conj (lxwb_to _ _ _ _ Xwbits (fun _ => or_intror eq_refl)) (conj _ (conj _ (conj Xin (conj Xret (conj _ (conj Xhd (conj _ _))))))))); [live_mode_tac | | unfold MSG_unknown_compression_method; lia | bk_side | fg_side].
          destruct Xflags as [X0 | [(X1 & _ & XO) | [(_ & Xr0) | Xg4]]]; [left; exact X0 | right; left | exfalso; destruct Hw as [E|[E|[E|E]]]; rewrite E in Xr0; discriminate Xr0
          | right; right; right; exact Xg4].
          split; [exact X1|]. split; [right; reflexivity | exact XO].
        * symex_reg HR' (19%bv : reg) as G18'. symex_reg HR' (26%bv : reg) as G25'. symex_reg HR' (23%bv : reg) as G24'.
          unfold LREG_arm, LVARS; cbn [w_r]. split; [lfix_close2 Hfr2 Hfr HR'|]. split; [| intros _; exact G26'].
          regs_via2 Hfr2 Hfr; first [exact G18' | exact G25' | exact G24' | match goal with |- ?G => idtac "REG2 LEFT" G end].
      + subst M2 M1.
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia]. }
    set (len := (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8) in *.
    set (r2 := irset_bits (irset_hold r1 (ir_hold r1 / 2 ^ 4)) (ir_bits r1 - 4)) in *.
    destruct (Z.ltb_spec 15 len) as [BW|BW]; cbn [orb].
    { (* [comment removed for export] *)
      assert (BW' : 7 < (ir_hold r1 / 2 ^ 4) mod 2 ^ 4) by (clear - BW; lia).
      arm_symexP hje_pins ilS 60%nat [false; false; false; true]
        [RVal (EVar 35%nat); RVal (ELit 595056260442243601); RVal (ELit 16209); RVal (EVar 35%nat)]
        [(14, EVar 45%nat)] [(45%nat, 8)] v r1 [is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1054))) M s6u_rom) R' HR' Hfr Hms.
      all: try wrap_brc Hw.
      all: try arm_side.
      all: match goal with |- ?G => idtac "LEFT3" G end.
      set (M1 := wbytes M (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrU.a_inflate_19)) in *.
      set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209)) in *.
      set (c' := icset_msg c MSG_invalid_window_size).
      assert (HM1 : LMEM v (mkW s c' r2) M1) by (apply (LMEM_regs v s c' r1 c' r2); [exact (LMEM_store_msg v C s c r1 M MSG_invalid_window_size HM Hput) | subst r2; reflexivity ..]).
      assert (HM2 : LMEM v (mkW (iset_mode s BAD) c' r2) M2).
      { apply (LMEM_store_scalar v C s c' r2 _ M1 8 _ HM1); [lia | cbn; lia | subst r2; exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_mode_h M1 (cv_S v) _ s BAD (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      pose proof (icset_msg_facts c MSG_invalid_window_size) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
      arm_disp C HM2 Hfr R2 Hms2 G26' Hfr2.
      exists R2, M2, (arm6_pc (is_mode (iset_mode s BAD))). split; [eapply msteps_trans; [| exact Hms2]; subst M2 M1; by_run Hms|].
      cbn [arm_post]. split; [reflexivity|]. split; [| split; [apply same_blocks_mode |]].
      + split; [exact HM2|]. split; [subst M2 M1; apply (RETC_regs v (mkW s c r1)); [retc_tower C HRC | subst r2; reflexivity]|]. split.
        * unfold LX; cbn [w_s w_c w_r]. subst c' r2. rewrite E11. cbn [ir_in ir_ret irset_bits irset_hold].
          replace (is_wrap (iset_mode s BAD)) with (is_wrap s) by (destruct s; reflexivity).
          replace (is_wbits (iset_mode s BAD)) with (is_wbits s) by (destruct s; reflexivity). replace (is_flags (iset_mode s BAD)) with (is_flags s) by (destruct s; reflexivity).
          replace (is_mode (iset_mode s BAD)) with BAD by (destruct s; reflexivity).
          replace (is_havedict (iset_mode s BAD)) with (is_havedict s) by (destruct s; reflexivity).
          refine (conj Xwrap (conj (lxwb_to _ _ _ _ Xwbits (fun _ => or_intror eq_refl)) (conj _ (conj _ (conj Xin (conj Xret (conj _ (conj Xhd (conj _ _))))))))); [live_mode_tac | | unfold MSG_invalid_window_size; lia | bk_side | fg_side].
          destruct Xflags as [X0 | [(X1 & _ & XO) | [(_ & Xr0) | Xg4]]]; [left; exact X0 | right; left | exfalso; destruct Hw as [E|[E|[E|E]]]; rewrite E in Xr0; discriminate Xr0
          | right; right; right; exact Xg4].
          split; [exact X1|]. split; [right; reflexivity | exact XO].
        * symex_reg HR' (19%bv : reg) as G18'. symex_reg HR' (26%bv : reg) as G25'. symex_reg HR' (23%bv : reg) as G24'. symex_reg HR' (25%bv : reg) as G22'.
          unfold LREG_arm, LVARS; cbn [w_r]. subst r2. cbn [ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next irset_bits irset_hold].
          split; [lfix_close2 Hfr2 Hfr HR'|]. split; [| intros _; exact G26'].
          regs_via2 Hfr2 Hfr; first [exact G24' | exact G22' | rewrite G18'; rewrite ?szwrap32_small by (clear - Rbits Hb16; lia); f_equal; lia | exact G25' | match goal with |- ?G => idtac "REG3 LEFT" G end].
      + subst M2 M1 r2. cbn [ir_put irset_bits irset_hold].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia]. }
    (* E9z step 3 (      ): set-16: wbits = 0 stores len (hdz_ok); wbits <> 0 and wbits < len is the second exit *)
    destruct (is_wbits s =? 0) eqn:E0; cbn [negb andb].
    { pose proof (hdz_ok v C s c r1 R M Hmode Hw Hwb HM HRC HX HJ RI CI Hb16 DV M8 ltac:(subst len; clear - BW; lia)
                    (or_introl (proj1 (Z.eqb_eq _ _) E0))) as HO.
      rewrite E0 in HO. exact HO. }
    destruct (Z.ltb_spec (is_wbits s) len) as [BW2|BW2].
    { (* [comment removed for export] *)
      assert (BW' : ~ 7 < (ir_hold r1 / 2 ^ 4) mod 2 ^ 4) by (clear - BW; lia).
      assert (BW2' : is_wbits s < (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8) by (subst len; exact BW2).
      arm_symexP hje_pins ilS 60%nat [false; false; false; false; false; false]
        [RVal (EVar 35%nat); RVal (ELit 595056260442243601); RVal (EVar 46%nat); RVal (ELit 16209); RVal (EVar 35%nat)]
        [(14, EVar 45%nat)] [(45%nat, 8); (46%nat, 24)] v r1 [is_wrap s; is_wbits s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1054))) M s6u_rom) R' HR' Hfr Hms.
      all: try wrap_brc Hw.
      all: try arm_side.
      all: match goal with |- ?G => idtac "LEFT3b" G end.
      set (M1 := wbytes M (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrU.a_inflate_19)) in *.
      set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209)) in *.
      set (c' := icset_msg c MSG_invalid_window_size).
      assert (HM1 : LMEM v (mkW s c' r2) M1) by (apply (LMEM_regs v s c' r1 c' r2); [exact (LMEM_store_msg v C s c r1 M MSG_invalid_window_size HM Hput) | subst r2; reflexivity ..]).
      assert (HM2 : LMEM v (mkW (iset_mode s BAD) c' r2) M2).
      { apply (LMEM_store_scalar v C s c' r2 _ M1 8 _ HM1); [lia | cbn; lia | subst r2; exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_mode_h M1 (cv_S v) _ s BAD (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      pose proof (icset_msg_facts c MSG_invalid_window_size) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
      arm_disp C HM2 Hfr R2 Hms2 G26' Hfr2.
      exists R2, M2, (arm6_pc (is_mode (iset_mode s BAD))). split; [eapply msteps_trans; [| exact Hms2]; subst M2 M1; by_run Hms|].
      cbn [arm_post]. split; [reflexivity|]. split; [| split; [apply same_blocks_mode |]].
      + split; [exact HM2|]. split; [subst M2 M1; apply (RETC_regs v (mkW s c r1)); [retc_tower C HRC | subst r2; reflexivity]|]. split.
        * unfold LX; cbn [w_s w_c w_r]. subst c' r2. rewrite E11. cbn [ir_in ir_ret irset_bits irset_hold].
          replace (is_wrap (iset_mode s BAD)) with (is_wrap s) by (destruct s; reflexivity).
          replace (is_wbits (iset_mode s BAD)) with (is_wbits s) by (destruct s; reflexivity). replace (is_flags (iset_mode s BAD)) with (is_flags s) by (destruct s; reflexivity).
          replace (is_mode (iset_mode s BAD)) with BAD by (destruct s; reflexivity).
          replace (is_havedict (iset_mode s BAD)) with (is_havedict s) by (destruct s; reflexivity).
          refine (conj Xwrap (conj (lxwb_to _ _ _ _ Xwbits (fun _ => or_intror eq_refl)) (conj _ (conj _ (conj Xin (conj Xret (conj _ (conj Xhd (conj _ _))))))))); [live_mode_tac | | unfold MSG_invalid_window_size; lia | bk_side | fg_side].
          destruct Xflags as [X0 | [(X1 & _ & XO) | [(_ & Xr0) | Xg4]]]; [left; exact X0 | right; left | exfalso; destruct Hw as [E|[E|[E|E]]]; rewrite E in Xr0; discriminate Xr0
          | right; right; right; exact Xg4].
          split; [exact X1|]. split; [right; reflexivity | exact XO].
        * symex_reg HR' (19%bv : reg) as G18'. symex_reg HR' (26%bv : reg) as G25'. symex_reg HR' (23%bv : reg) as G24'. symex_reg HR' (25%bv : reg) as G22'.
          unfold LREG_arm, LVARS; cbn [w_r]. subst r2. cbn [ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next irset_bits irset_hold].
          split; [lfix_close2 Hfr2 Hfr HR'|]. split; [| intros _; exact G26'].
          regs_via2 Hfr2 Hfr; first [exact G24' | exact G22' | rewrite G18'; rewrite ?szwrap32_small by (clear - Rbits Hb16; lia); f_equal; lia | exact G25' | match goal with |- ?G => idtac "REG3b LEFT" G end].
      + subst M2 M1 r2. cbn [ir_put irset_bits irset_hold].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia]. }
    (* [comment removed for export] *)
    assert (BW2n : ~ is_wbits s < (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8) by (subst len; clear - BW2; lia).
    pose proof (hdz_ok v C s c r1 R M Hmode Hw Hwb HM HRC HX HJ RI CI Hb16 DV M8 ltac:(subst len; clear - BW; lia)
                  (or_intror BW2n)) as HO.
    rewrite E0 in HO. exact HO.
  Qed.

  (** an even wrap (2 / 6) without a gzip header: + 0x1060 .. + 0x10a4: "incorrect header check", mode := BAD .. + 0x170 *)
  Lemma hdz_bad0 : forall s c r1 R M,
    is_mode s = HEAD -> (is_wrap s = 2 \/ is_wrap s = 6) ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> HJE v (is_wrap s) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1054))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r1) M (ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_incorrect_header_check) r1)) R' M' pc'.
  Proof.
    intros s c r1 R M Hmode Hw HM HRC HX HJ RI. open_hje HJ.
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. open_rinv RI. open_frame Mfr. unfold mapped in *.
    assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Hw; lia).
    assert (Hw1 : Z.land (is_wrap s) 1 = 0) by (clear - Hw; destruct Hw as [-> | ->]; reflexivity).
    assert (Hw1' : is_wrap s mod 2 = 0) by (clear - Hw; destruct Hw as [-> | ->]; reflexivity).
    arm_symexP hd_pins ilS 30%nat [true] [RVal (EVar 35%nat)]
      [(14, EVar 45%nat)] [(45%nat, 8)] v r1 [is_wrap s] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1054))) M s6u_rom) R' HR' Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "HBAD0 LEFT" G end.
    set (M1 := wbytes M (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrU.a_inflate_11)) in *.
    set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209)) in *.
    set (c' := icset_msg c MSG_incorrect_header_check).
    assert (HM1 : LMEM v (mkW s c' r1) M1) by (exact (LMEM_store_msg v C s c r1 M MSG_incorrect_header_check HM Hput)).
    assert (HM2 : LMEM v (mkW (iset_mode s BAD) c' r1) M2).
    { apply (LMEM_store_scalar v C s c' r1 _ M1 8 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6_upd_mode_h M1 (cv_S v) _ s BAD (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    pose proof (icset_msg_facts c MSG_incorrect_header_check) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
    arm_disp C HM2 Hfr R2 Hms2 G26' Hfr2.
    exists R2, M2, (arm6_pc (is_mode (iset_mode s BAD))). split; [eapply msteps_trans; [| exact Hms2]; subst M2 M1; by_run Hms|].
    cbn [arm_post]. split; [reflexivity|]. split; [| split; [apply same_blocks_mode |]].
    + split; [exact HM2|]. split; [subst M2 M1; retc_tower C HRC|]. split.
      * unfold LX; cbn [w_s w_c w_r]. subst c'. rewrite E11. replace (is_wrap (iset_mode s BAD)) with (is_wrap s) by (destruct s; reflexivity).
        replace (is_wbits (iset_mode s BAD)) with (is_wbits s) by (destruct s; reflexivity). replace (is_flags (iset_mode s BAD)) with (is_flags s) by (destruct s; reflexivity).
        replace (is_mode (iset_mode s BAD)) with BAD by (destruct s; reflexivity).
        replace (is_havedict (iset_mode s BAD)) with (is_havedict s) by (destruct s; reflexivity).
        refine (conj Xwrap (conj (lxwb_to _ _ _ _ Xwbits (fun _ => or_intror eq_refl)) (conj _ (conj _ (conj Xin (conj Xret (conj _ (conj Xhd (conj _ _))))))))); [live_mode_tac | | unfold MSG_incorrect_header_check; lia | bk_side | fg_side].
        destruct Xflags as [X0 | [(X1 & _ & XO) | [(_ & Xr0) | Xg4]]]; [left; exact X0 | right; left | exfalso; destruct Hw as [E|E]; rewrite E in Xr0; discriminate Xr0
        | right; right; right; exact Xg4].
        split; [exact X1|]. split; [right; reflexivity | exact XO].
      * symex_reg HR' (19%bv : reg) as G18'. symex_reg HR' (26%bv : reg) as G25'. symex_reg HR' (23%bv : reg) as G24'.
        unfold LREG_arm, LVARS; cbn [w_r]. split; [lfix_close2 Hfr2 Hfr HR'|]. split; [| intros _; exact G26'].
        regs_via2 Hfr2 Hfr; first [exact G18' | exact G25' | exact G24' | match goal with |- ?G => idtac "HBAD0 REG LEFT" G end].
    + subst M2 M1.
      apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
  Qed.
End HdzSec.
End FXG.
