(*         (P2-C,           ): the P twin of                  (      , E12). EXTRA after its head check on the dsl plain
   image (inflate + 0x1114): no header crc -> + 0x1158 (ex_nocrc); then next += copy, have -= copy, length -= copy
   (stored at S + 108); length <> 0 leaves via + 0x1174 -> + 0x1b70 (ex_post_leave); length = 0: length := 0,
   mode := NAME, into NAME's code at + 0x1184 (ex_post_name). LFIX holds throughout. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzCom1p InflGzExtMp InflGzExt1p.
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

Section ExtPost.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac reg_close HR1 Hfr :=
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G; rewrite ?szwrap32_small by lia;
              first [ reflexivity | apply zw_neg_mod | f_equal; lia | match goal with |- ?GG => idtac "EXP REG" GG end ] end
          | match goal with |- ?GG => idtac "EXP CLOSE LEFT" GG end ].

  (** no header crc: + 0x1114 straight to + 0x1158 *)
  Lemma ex_nocrc : forall s c r copy R M,
    hcrc_on s = false -> LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> 0 <= is_wrap s < 8 -> 0 < copy < 2 ^ 31 ->
    EXR v r copy R -> getr R 12 = zw (is_flags s mod 2 ^ 32) ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x110c))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1150))) M s6p_rom)
      /\ EXR v r copy R1.
  Proof using C.
    intros s c r copy R M Hon HM RI Hwr Hc HL G12.
    destruct HL as (HF & G9 & G18 & G1 & G22 & G23 & G26 & G27). open_fix HF.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    pose proof (is6p_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    unfold hcrc_on in Hon.
    destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [F0 | F1].
    - assert (F0' : Z.land (is_flags s mod 2 ^ 32) 512 = 0) by (rewrite land_mod32_m by lia; exact F0).
      arm_symexP_open (exr_pins) ilEx 8%nat [true] (@nil (option expr)) [(12, EVar 46%nat)] [(45%nat, 2 ^ 31); (46%nat, 2 ^ 32)] v r
        [copy; is_flags s mod 2 ^ 32] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x110c))) M s6p_rom) R1 HR1 Hfr Hms.
      5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXN0 LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold EXR, LFIX, INF_FRAME. reg_close HR1 Hfr.
    - assert (W0 : Z.land (is_wrap s) 4 = 0).
      { rewrite (proj2 (Z.eqb_neq _ _) F1) in Hon. cbn [negb andb] in Hon. apply Bool.negb_false_iff in Hon. apply Z.eqb_eq. exact Hon. }
      assert (F1' : Z.land (is_flags s mod 2 ^ 32) 512 <> 0) by (rewrite land_mod32_m by lia; exact F1).
      arm_symexP_open (exr_pins) ilEx 8%nat [false; true] [RVal (EVar 47%nat)] [(12, EVar 46%nat)] [(45%nat, 2 ^ 31); (46%nat, 2 ^ 32); (47%nat, 8)] v r
        [copy; is_flags s mod 2 ^ 32; is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x110c))) M s6p_rom) R1 HR1 Hfr Hms.
      5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXN1 LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold EXR, LFIX, INF_FRAME. reg_close HR1 Hfr.
  Qed.

  (** + 0x1158, length - copy <> 0: the leave *)
  Lemma ex_post_leave : forall s c r copy R M,
    0 < copy <= ir_have r -> copy < is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> EXR v r copy R ->
    exists R1 M1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1150))) M s6p_rom) (mkst R1 (Z_to_bv 64 pc6p_leave) M1 s6p_rom)
      /\ M1 = wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (is_length s - copy))
      /\ LREG_leave v (mkW s c (irset_next (irset_have r (wrap32 (ir_have r - copy))) (ir_next r + copy))) R1.
  Proof using C.
    intros s c r copy R M Hc Hl HM HRC RI HL. pose proof (sz32_cases (is_length s) ltac:(lia)) as SZ.
    pose proof (sz32_cases (is_length s - copy) ltac:(lia)) as SZ2.
    destruct HL as (HF & G9 & G18 & G1 & G22 & G23 & G26 & G27). open_fix HF.
    open_ictx C. open_lmem HM. open_frame Mfr. open_retc HRC. open_rinv RI. unfold mapped in *.
    pose proof (is6p_length_h _ _ _ _ Msc) as C92.
    arm_symexP_open (exr_pins) ilS 12%nat [true] [RVal (EVar 46%nat); RVal (EVar 47%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 31); (46%nat, 2 ^ 32); (47%nat, 2 ^ 64)] v r [copy; is_length s; ir_ret r mod 2 ^ 64] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1150))) M s6p_rom) R1 HR1 Hfr Hms.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _ _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXPL LEFT" G end.
    match type of Hms with msteps _ _ (mkst _ _ ?Mx _) => exists R1, Mx end.
    split; [by_run Hms|]. split.
    { f_equal. rewrite <- (SymExec.Z_to_le_bytes_mod 4 (szwrap 32 (is_length s - copy))), <- (SymExec.Z_to_le_bytes_mod 4 (is_length s - copy)).
      f_equal. change (8 * Z.of_nat 4) with 32. apply szwrap32_mod. }
    set (r1 := irset_next (irset_have r (wrap32 (ir_have r - copy))) (ir_next r + copy)).
    assert (E9 : ir_have r1 = wrap32 (ir_have r - copy)) by reflexivity. rewrite wrap32_id in E9 by lia.
    assert (E26 : ir_next r1 = ir_next r + copy) by reflexivity.
    assert (E18 : ir_put r1 = ir_put r) by reflexivity. assert (E1 : ir_left r1 = ir_left r) by reflexivity.
    assert (E22 : ir_hold r1 = ir_hold r) by reflexivity.
    assert (E23 : ir_bits r1 = ir_bits r) by reflexivity. assert (Er : ir_ret r1 = ir_ret r) by reflexivity.
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. rewrite E9, E26, E18, E1, E22, E23, Er.
    reg_close HR1 Hfr.
  Qed.

  (** + 0x1158, length - copy = 0: length := 0, mode := NAME, into NAME's code at + 0x1184 *)
  Lemma ex_post_name : forall s c r copy R M,
    0 < copy <= ir_have r -> is_length s = copy ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> EXR v r copy R ->
    exists R1 M1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1150))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x117c))) M1 s6p_rom)
      /\ M1 = wbytes (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16186)
      /\ LFIX v R1 /\ LVARS v (mkW s c (irset_next (irset_have r (wrap32 (ir_have r - copy))) (ir_next r + copy))) R1.
  Proof using C.
    intros s c r copy R M Hc Hl HM RI HL.
    assert (Z0 : szwrap 32 (is_length s - copy) mod 2 ^ 64 = 0) by (rewrite Hl, Z.sub_diag; reflexivity).
    destruct HL as (HF & G9 & G18 & G1 & G22 & G23 & G26 & G27). open_fix HF.
    open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. unfold mapped in *.
    pose proof (is6p_length_h _ _ _ _ Msc) as C92.
    arm_symexP_open (exr_pins) ilS 12%nat [false] [RVal (EVar 46%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 31); (46%nat, 2 ^ 32)] v r [copy; is_length s] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1150))) M s6p_rom) R1 HR1 Hfr Hms.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _ _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXPN LEFT" G end.
    match type of Hms with msteps _ _ (mkst _ _ ?Mx _) => exists R1, Mx end.
    split; [by_run Hms|]. split.
    { rewrite Hl, Z.sub_diag. reflexivity. }
    set (r1 := irset_next (irset_have r (wrap32 (ir_have r - copy))) (ir_next r + copy)).
    assert (E9 : ir_have r1 = wrap32 (ir_have r - copy)) by reflexivity. rewrite wrap32_id in E9 by lia.
    assert (E26 : ir_next r1 = ir_next r + copy) by reflexivity.
    assert (E18 : ir_put r1 = ir_put r) by reflexivity. assert (E1 : ir_left r1 = ir_left r) by reflexivity.
    assert (E22 : ir_hold r1 = ir_hold r) by reflexivity.
    assert (E23 : ir_bits r1 = ir_bits r) by reflexivity.
    unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. rewrite E9, E26, E18, E1, E22, E23.
    reg_close HR1 Hfr.
  Qed.
End ExtPost.
End FXG.
