(*         (P2-E13,           ): the P twin of                  (          /           , E13): EXTRA with a gz_header,
   after the memcpy, on the dsl plain image. memcpy returns to + 0x10fc, which reloads the flags with `lw` (sign-extended,
   unlike the `lwu` before the head check), a1 / a0 / t6 from the frame, ra := s0 (left) and t4 := 30 (exh_ret), then
   + 0x1114 as        's E12 twin. InflGzExt2p.ex_nocrc / InflGzExt3p.ex_crc take a2 = the zero-extended flags;
   ex_nocrc_g / ex_crc_g are the same walks for any a2 with the same bit 9 (their texts are        's, cut by
                              , a2 abstract). *)
(*             (              ,      speed fix,           ; statements unchanged, proof text only): step 1 cleanup ::=
   idtac (local); each symbolic run with symex's five side conditions in separate sentences (text-local symex_open /
   ob_* / arm_symexP_open / arm_symex_open, the form of          's Ifw1         ;                  (a)); fb goals by
   ob_fbq (context-free closers first); Section lemmas pinned Proof using (their arity as built in      ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvKit InflateInvRun ZChkAdl InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import Callee6cp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6P Require Import InflGzChk0p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzCom1p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzComMp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzCom3p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExtMp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExt1p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExt2p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExt3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdExt1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require CkZAgree.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(*      (           , the method of          's Ifw1         ): SymEx2Tac.symex with its five side-condition assertions left
   OPEN as goals 1-5 (scs, pins, vb, fb, sok); the main branch (symex_sound, R HR Hfr Hms) is finished in the same sentence.
   ob_sc .. ob_sok are the tactics symex runs in those assert branches, word for word; a caller proves them in separate
   sentences, last goal first. arm_symexP_open / arm_symex_open are InflArmLib6p.arm_symexP / arm_symex word for word over
   symex_open. The engine is unchanged. *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let fbv := eval vm_compute in (c_fb C) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                          ss1 scs
                          ltac:(vm_compute; reflexivity)
                          ltac:(reflexivity)
                          ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                          Hsc Hpins Hvb Hfb Hsok)
                as (R & HR & Hfr & Hinv & Hms);
              clear Hsc Hpins Hvb Hfb Hsok;
              let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
              change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
              symex_cbn_in Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.
Local Ltac ob_sc :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symex_cbn; symex_auto.
Local Ltac ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac ob_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
(* ob_sok_a / ob_sok_b0 / ob_sok_b: ob_sok in parts (         's Ifw1 split; b0 = b up to its lia steps). ob_fbq: ob_fb with
   two context-free closers tried first (SymEx2Tac.F0 is the constant 0; famA's bmod / hmod / wmod ranges, the lemmas
   InflArmLib6p.fam_side applies); without them each such goal paid several failing whole-context lia calls before
   arm_side's fam_side closed it (InflHdHd3p: 4.3 s -> under 0.8 s per run). *)
Local Ltac ob_sok_a :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac ob_sok_b0 :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac ob_sok_b :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_fbq :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; cbv [F0]; split; [apply Z.le_refl | reflexivity]);
  try (intros; cbn [famA]; first [ apply bmod_range | apply hmod_range | apply wmod_range ]);
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac arm_symexP_open P C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  let pins := eval vm_compute in (P ++ xpins) in
  let vb := eval vm_compute in (arm_vb ++ xvb) in
  let pv := eval cbn [arm_pvals app] in (arm_pvals v r ++ xvals) in
  symex_open DPImg.psegs C fuel dirs rds pins vb NoRegions pv rvals Fam F0' ms R HR Hfr Hms.
Local Ltac arm_symex_open C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  arm_symexP_open arm_pins C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma exh_land_mod_k : forall a k m, 0 <= k -> 0 <= m < 2 ^ k -> Z.land (a mod 2 ^ k) m = Z.land a m.
Proof using.
  intros a k m Hk Hm. rewrite <- (Z.land_ones a k) by lia. rewrite <- Z.land_assoc, (Z.land_comm (Z.ones k) m), Z.land_ones by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.
(** bit 9 of the sign-extended flags word *)
Lemma exh_land512_sz : forall f, Z.land (szwrap 32 (f mod 2 ^ 32) mod 2 ^ 64) 512 = Z.land f 512.
Proof using.
  intros f. rewrite <- (exh_land_mod_k _ 32 512) by lia.
  rewrite Z.mod_mod_divide by (exists (2 ^ 32); reflexivity).
  rewrite szwrap_eqm by lia. rewrite Z.mod_mod by lia. apply exh_land_mod_k; lia.
Qed.

Section ExtRet.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac reg_close HR1 Hfr :=
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G; rewrite ?szwrap32_small by lia;
              first [ reflexivity | apply zw_neg_mod | f_equal; lia
                    | (change 18446744073709535436 with ((-16180) mod 2 ^ 64); rewrite zw_neg_mod; reflexivity)
                    | match goal with |- ?GG => idtac "EXP REG" GG end ] end
          | match goal with |- ?GG => idtac "EXP CLOSE LEFT" GG end ].

  (** EXRc's registers as pins (gp / tp by the frame) *)
  Definition exc_pins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (22, EAdd (EVar 33%nat) (ELit 168)); (25, ELit AddrP.a_inflate_1);
     (20, ELit 16209); (18, EVar 36%nat); (19, EAdd (EVar 37%nat) (EVar 38%nat)); (9, EVar 39%nat); (23, EVar 40%nat);
     (24, EVar 41%nat); (27, EAdd (EVar 43%nat) (EVar 44%nat)); (26, EVar 45%nat)].

  (** memcpy's return point + 0x10fc .. + 0x1114: a2 := the flags (`lw`), a1 / a0 / t6 from the frame, ra := s0,
      t4 := 30 *)
  Lemma exh_ret : forall s c r copy R M,
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> 0 < copy < 2 ^ 31 -> EXRc v r copy R ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x10f4))) M s6p_rom)
                      (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x110c))) M s6p_rom)
      /\ EXR v r copy R1 /\ getr R1 12 = zw (szwrap 32 (is_flags s mod 2 ^ 32)).
  Proof using C.
    intros s c r copy R M HM RI Hc HL.
    destruct HL as (G2 & G25 & G21 & G24 & G19 & G3 & G4 & G9 & G18 & G8 & G22 & G23 & G26 & G27). unfold INF_FRAME in G2.
    open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. unfold mapped in *.
    pose proof (is6p_flags_h _ _ _ _ Msc) as C24.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    (* zlib 1.4 (                 ): + 0x10f4 `lw a2,28(s0)`, then `ld a0,96(sp)` BEFORE `ld a1,104(sp)` *)
    arm_symexP_open exc_pins ilEx 10%nat (@nil bool)
      [RVal (EVar 46%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 18446744073709535436)] (@nil (Z * expr))
      [(45%nat, 2 ^ 31); (46%nat, 2 ^ 32)] v r [copy; is_flags s mod 2 ^ 32] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x10f4))) M s6p_rom) R1 HR1 Hfr Hms.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXRT LEFT" G end.
    exists R1. split; [by_run Hms|]. unfold EXR, LFIX, INF_FRAME. reg_close HR1 Hfr.
  Qed.

  (** InflGzExt2p.ex_nocrc with a2 = any F with the flags' bit 9 *)
  Lemma ex_nocrc_g : forall s c r copy R M F,
    hcrc_on s = false -> LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> 0 <= is_wrap s < 8 -> 0 < copy < 2 ^ 31 ->
    EXR v r copy R -> getr R 12 = zw F -> 0 <= F < 2 ^ 64 -> Z.land F 512 = Z.land (is_flags s) 512 ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x110c))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1150))) M s6p_rom)
      /\ EXR v r copy R1.
  Proof using C.
    intros s c r copy R M F Hon HM RI Hwr Hc HL G12 HFr HF9.
    destruct HL as (HF & G9 & G18 & G1 & G22 & G23 & G26 & G27). open_fix HF.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    pose proof (is6p_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    unfold hcrc_on in Hon.
    destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [F0 | F1].
    - assert (F0' : Z.land F 512 = 0) by (rewrite HF9; exact F0).
      arm_symexP_open (exr_pins) ilEx 8%nat [true] (@nil (option expr)) [(12, EVar 46%nat)] [(45%nat, 2 ^ 31); (46%nat, 2 ^ 64)] v r
        [copy; F] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x110c))) M s6p_rom) R1 HR1 Hfr Hms.
      5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXNG0 LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold EXR, LFIX, INF_FRAME. reg_close HR1 Hfr.
    - assert (W0 : Z.land (is_wrap s) 4 = 0).
      { rewrite (proj2 (Z.eqb_neq _ _) F1) in Hon. cbn [negb andb] in Hon. apply Bool.negb_false_iff in Hon. apply Z.eqb_eq. exact Hon. }
      assert (F1' : Z.land F 512 <> 0) by (rewrite HF9; exact F1).
      arm_symexP_open (exr_pins) ilEx 8%nat [false; true] [RVal (EVar 47%nat)] [(12, EVar 46%nat)] [(45%nat, 2 ^ 31); (46%nat, 2 ^ 64); (47%nat, 8)] v r
        [copy; F; is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x110c))) M s6p_rom) R1 HR1 Hfr Hms.
      5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXNG1 LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold EXR, LFIX, INF_FRAME. reg_close HR1 Hfr.
  Qed.

End ExtRet.

Section ExtCrcG.
  Variable v : icv.
  Hypothesis C : ictx v.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.

  Lemma ex_crc_g : forall s c r copy R M F,
    hcrc_on s = true -> 0 < copy <= ir_have r -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    EXR v r copy R -> getr R 12 = zw F -> 0 <= F < 2 ^ 64 -> Z.land F 512 = Z.land (is_flags s) 512 ->
    exists R1 M1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x110c))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1150))) M1 s6p_rom)
      /\ EXR v r copy R1 /\ LMEM v (mkW (cm_s1 s c r copy) c r) M1 /\ RETC v (mkW (cm_s1 s c r copy) c r) M1
      /\ MFRAME v (ir_put r) (ir_put r) M M1 /\ 0 <= is_check (cm_s1 s c r copy) < 2 ^ 64.
  Proof using C CRC ROMok.
    intros s c r copy R M F Hon Hc Hwr Hck HM HRC RI CI HL G12 HFr HF9. pose proof Hon as Hon0.
    destruct HL as (HF & G9 & G18 & G1 & G22 & G23 & G26 & G27). open_fix HF.
    open_ictx C. open_lmem HM. open_retc HRC. open_rinv RI. open_cinv CI. open_frame Mfr. unfold mapped in *.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (is6p_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b. pose proof (is6p_check_h _ _ _ _ Msc) as C32.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    unfold hcrc_on in Hon. apply andb_prop in Hon. destruct Hon as [F1 W1].
    apply Bool.negb_true_iff, Z.eqb_neq in F1. apply Bool.negb_true_iff, Z.eqb_neq in W1.
    assert (F1' : Z.land F 512 <> 0) by (rewrite HF9; exact F1).
    arm_symexP_open exr_pins (ilSx [AddrP.f_crc32] []) 16%nat [false; false] [RVal (EVar 47%nat); RVal (EVar 48%nat)] [(12, EVar 46%nat)]
      [(45%nat, 2 ^ 31); (46%nat, 2 ^ 64); (47%nat, 8); (48%nat, 2 ^ 64)] v r
      [copy; F; is_wrap s; is_check s] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x110c))) M s6p_rom) R1 HR1 Hfr1 Hms1.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _ _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXCG1 LEFT" G end.
    symex_reg HR1 (10%bv : reg) as A10. symex_reg HR1 (11%bv : reg) as A11. symex_reg HR1 (12%bv : reg) as A12. symex_reg HR1 (1%bv : reg) as A1.
    symex_reg HR1 (9%bv : reg) as A8.
    assert (A2 : getr R1 2 = zw (cv_sp v - 224)) by (rewrite (Hfr1 (2%bv : reg) eq_refl); exact G2).
    set (n := Z.to_nat copy).
    assert (Hn : Z.of_nat n = copy) by (subst n; apply Z2Nat.id; lia).
    set (d := cbytes (arr_get (ic_input c)) (ir_next r) n).
    assert (Hlen : length d = n) by (subst d; apply cbytes_length).
    pose proof (cells_rdn_bytes DPImg.psegs M (cv_I0 v) (cv_NI v) (arr_get (ic_input c)) (ir_next r) n Minp
                  ltac:(clear - Rnx0; lia) ltac:(rewrite Hn; clear - Hc Rnx0 Rhv0 Rnh; lia) ltac:(clear - CI0; lia) ltac:(clear - CI0; lia)) as Hrdn.
    fold d in Hrdn. rewrite <- Hlen in Hrdn.
    destruct (CRC M R1 (is_check s) (cv_I0 v + ir_next r) d (cv_sp v - 224) (zw (addr! (AddrP.f_inflate + 0x1134))) Hrdn
                ltac:(clear - Hck; lia) ltac:(clear - CI0 Rnx0; lia)
                ltac:(rewrite Hlen, Hn; clear - CI0 Hc Rnx0 Rhv0 Rnh; lia) ltac:(rewrite Hlen, Hn; clear - CI0 Hc Rhv0 Rnh Rnx0; lia)
                ltac:(unfold CRC_FR6pJ; clear - Csp; lia) ltac:(clear - Csp; lia))
      as (R2 & mem3 & Hms2 & B10 & B2 & Hfr2 & AG & Hgrow).
    { intros x Hx. apply Mmap_f. unfold CRC_FR6pJ in Hx. clear - Hx. lia. }
    { rewrite Hlen, Hn. intros _. specialize (CfI ltac:(clear - CI0; lia)). unfold sep, CRC_FR6pJ in *. clear - CfI Hc Rnx0 Rhv0 Rnh CI0. lia. }
    { apply ROMok. exact Mrod. }
    { apply ret_ok_lit; [lia | reflexivity]. }
    { exact A1. }
    { exact A2. }
    { exact A10. }
    { change (reg_get R1 11) with (getr R1 11). rewrite A11. reflexivity. }
    { change (reg_get R1 12) with (getr R1 12). rewrite A12, Hlen, Hn. reflexivity. }
    assert (Hbm : Forall (fun b => 0 <= b < 256) (map bv_unsigned d)).
    { apply Forall_forall. intros b Hb. apply in_map_iff in Hb. destruct Hb as (y & <- & _).
      pose proof (bv_unsigned_in_range _ y) as Ry. unfold bv_modulus in Ry. change (2 ^ Z.of_N 8) with 256 in Ry. exact Ry. }
    assert (EC0 : CkModel.crc32_z_model (cv_I0 v + ir_next r) (is_check s) (map bv_unsigned d) = icrc32_upd (is_check s) (map bv_unsigned d))
      by (rewrite CkZAgree.crc32_z_agree by exact Hbm; reflexivity).
    set (A := icrc32_upd (is_check s) (arr_slice (ic_input c) (ir_next r) copy)).
    assert (EC : CkModel.crc32_z_model (cv_I0 v + ir_next r) (is_check s) (map bv_unsigned d) = A).
    { rewrite EC0. subst A d. f_equal.
      pose proof (bZ_cbytes (ic_input c) (ir_next r) n) as HbZ. rewrite Hn in HbZ. apply HbZ.
      intros i Hi. apply Cinb. clear - Hi Hc Rnx0 Rhv0 Rnh. lia. }
    assert (HA32 : 0 <= A < 2 ^ 32) by (rewrite <- EC, EC0; apply icrc32_upd_range32; exact Hbm).
    rewrite EC in B10. change (reg_get R2 10) with (getr R2 10) in B10. change (reg_get R2 2) with (getr R2 2) in B2.
    assert (AG' : agree_out (SCR v) M mem3).
    { eapply agree_out_weaken; [exact AG|]. intros x Hx. unfold SCR, INF_FRAME, INF_SCRATCH, CRC_FR6pJ in *. cbn in Hx |- *. clear - Hx. lia. }
    pose proof (LMEM_agree_scratch v C s c r M mem3 HM Hput AG' Hgrow) as HM3.
    pose proof (RETC_agree_scratch v C (mkW s c r) M mem3 HRC AG') as HRC3.
    assert (HF3 : MFRAME v (ir_put r) (ir_put r) M mem3).
    { split; [lia|]. split; [exact Hgrow|].
      intros x N1 N2 N3 N4. rewrite (AG x) by (unfold in_franges, CRC_FR6pJ, INF_FRAME, INF_SCRATCH in *; cbn; clear - N1; lia); reflexivity. }
    assert (P25 : getr R2 8 = zw (cv_S v)) by (rewrite (Hfr2 (8%bv : reg) eq_refl), (Hfr1 (8%bv : reg) eq_refl); exact G25).
    assert (P21 : getr R2 22 = zw (cv_S v + 168)) by (rewrite (Hfr2 (22%bv : reg) eq_refl), (Hfr1 (22%bv : reg) eq_refl); exact G21).
    assert (P24 : getr R2 25 = zw A6P_JTAB) by (rewrite (Hfr2 (25%bv : reg) eq_refl), (Hfr1 (25%bv : reg) eq_refl); exact G24).
    assert (P19 : getr R2 20 = zw 16209) by (rewrite (Hfr2 (20%bv : reg) eq_refl), (Hfr1 (20%bv : reg) eq_refl); exact G19).
    assert (P9 : getr R2 18 = zw (ir_have r)) by (rewrite (Hfr2 (18%bv : reg) eq_refl), (Hfr1 (18%bv : reg) eq_refl); exact G9).
    assert (P18 : getr R2 19 = zw (cv_P0 v + ir_put r)) by (rewrite (Hfr2 (19%bv : reg) eq_refl), (Hfr1 (19%bv : reg) eq_refl); exact G18).
    assert (P22 : getr R2 23 = zw (ir_hold r)) by (rewrite (Hfr2 (23%bv : reg) eq_refl), (Hfr1 (23%bv : reg) eq_refl); exact G22).
    assert (P23 : getr R2 24 = zw (ir_bits r)) by (rewrite (Hfr2 (24%bv : reg) eq_refl), (Hfr1 (24%bv : reg) eq_refl); exact G23).
    assert (P26 : getr R2 27 = zw (cv_I0 v + ir_next r)) by (rewrite (Hfr2 (27%bv : reg) eq_refl), (Hfr1 (27%bv : reg) eq_refl); exact G26).
    assert (P27 : getr R2 26 = zw copy) by (rewrite (Hfr2 (26%bv : reg) eq_refl), (Hfr1 (26%bv : reg) eq_refl); exact G27).
    assert (P8 : getr R2 9 = zw (ir_left r)) by (rewrite (Hfr2 (9%bv : reg) eq_refl); exact A8).
    assert (P3 : getr R2 3 = getr (cv_R0 v) 3) by (rewrite (Hfr2 (3%bv : reg) eq_refl), (Hfr1 (3%bv : reg) eq_refl); exact G3).
    assert (P4 : getr R2 4 = getr (cv_R0 v) 4) by (rewrite (Hfr2 (4%bv : reg) eq_refl), (Hfr1 (4%bv : reg) eq_refl); exact G4).
    clear Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W.
    clear Fsv F104 F96 F88 F72 F56 F48 F40 F32 F24 F16 F8 Fd0 C16 C16b C32 Mret.
    pose proof HM3 as HM3'. open_lmem HM3'. open_frame Mfr. unfold mapped in *.
    (* + 0x113c .. + 0x1158: t4 := 30, t6 := 88(sp), ra := s0 (left), a1 := flush, a0 := ZP, check := the result *)
    arm_symexP_open [(2, EVar 32%nat); (8, EVar 33%nat); (10, EVar 46%nat); (22, EAdd (EVar 33%nat) (ELit 168)); (25, ELit AddrP.a_inflate_1);
                (20, ELit 16209); (18, EVar 36%nat); (19, EAdd (EVar 37%nat) (EVar 38%nat)); (23, EVar 40%nat); (24, EVar 41%nat);
                (27, EAdd (EVar 43%nat) (EVar 44%nat)); (26, EVar 45%nat); (9, EVar 39%nat)]
      (ilSx [(addr! (AddrP.f_inflate + 0x1150))] []) 10%nat (@nil bool) [RVal (ELit 18446744073709535436); RVal (EVar 35%nat); RVal (EVar 34%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 31); (46%nat, 2 ^ 32)] v r [copy; A] NoVals (famA c s)
      (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1134))) mem3 s6p_rom) R3 HR3 Hfr3 Hms3.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _ _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXCG2 LEFT" G end.
    set (M4 := wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) in *.
    assert (Es1 : cm_s1 s c r copy = iset_check s A) by (unfold cm_s1; rewrite Hon0; reflexivity).
    rewrite Es1.
    assert (HM4 : LMEM v (mkW (iset_check s A) c r) M4).
    { apply (LMEM_store_scalar v C s c r _ mem3 40 _ HM3); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_check_h mem3 (cv_S v) _ s A (lm_sc _ _ _ HM3)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    exists R3, M4. split.
    { apply (msteps_trans _ _ (mkst R1 (Z_to_bv 64 AddrP.f_crc32) M s6p_rom)); [by_run Hms1|].
      apply (msteps_trans _ _ (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1134))) mem3 s6p_rom)); [by_run Hms2|].
      subst M4. by_run Hms3. }
    split.
    { unfold EXR, LFIX, INF_FRAME; repeat match goal with |- _ /\ _ => split end;
        first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr3 n eq_refl); assumption end
              | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR3 n as G; rewrite G;
                  first [ reflexivity | change 18446744073709535436 with ((-16180) mod 2 ^ 64); rewrite zw_neg_mod; reflexivity ] end
              | match goal with |- ?GG => idtac "EXCG EXR LEFT" GG end ]. }
    split; [exact HM4|]. split; [subst M4; retc_tower C HRC3|].
    split; [subst M4; apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [exact HF3 | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]|].
    change (is_check (iset_check s A)) with A. lia.
  Qed.
End ExtCrcG.
End FXG.

