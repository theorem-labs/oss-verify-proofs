(*         (P2-C,           ): the P twin of                  (      , E12). EXTRA's code on the dsl plain image
   (inflate + 0xf74) up to the header-crc check. FEXTRA clear: length := 0, mode := NAME, into NAME's code at + 0x1184
   (ex_skip). FEXTRA set: s11 := copy = min(length, have) (`lw` length, `bltu`); copy = 0: length <> 0 leaves (+ 0x1174
   -> + 0x1b70; ex_zleave), length = 0 goes to NAME (ex_zname); copy <> 0 (head NULL): to + 0x1114 (ex_pre), with the
   flags word still in a2. P keeps 16209 in s3 and ZP / flush in a0 / a1 throughout, so every invariant here has the
   whole LFIX. The rest (crc, have -= copy, length -= copy, leave or NAME) is InflGzExt2p. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExtMp.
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

Lemma land_mod32_m : forall a m, 0 <= m < 2 ^ 32 -> Z.land (a mod 2 ^ 32) m = Z.land a m.
Proof using.
  intros a m Hm. rewrite <- (Z.land_ones a 32) by lia. rewrite <- Z.land_assoc, (Z.land_comm (Z.ones 32) m), Z.land_ones by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.

(** `lw` sign-extends the 32-bit length; its 64-bit value, as `bltu` / `bnez` see it *)
Lemma szwrap32_hi : forall L, 2 ^ 31 <= L < 2 ^ 32 -> szwrap 32 L = L - 2 ^ 32.
Proof using.
  intros L H. unfold szwrap. replace (32 - 1) with 31 by lia.
  replace (L + 2 ^ 31) with ((L - 2 ^ 31) + 1 * 2 ^ 32) by lia. rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia.
Qed.
Lemma sz32_cases : forall L, 0 <= L < 2 ^ 32 ->
  (szwrap 32 L mod 2 ^ 64 = L /\ L < 2 ^ 31) \/ (szwrap 32 L mod 2 ^ 64 = L - 2 ^ 32 + 2 ^ 64 /\ 2 ^ 31 <= L).
Proof using.
  intros L H. destruct (Z.ltb_spec L (2 ^ 31)) as [Lo | Hi].
  - left. rewrite szwrap32_small by lia. rewrite Z.mod_small by lia. lia.
  - right. rewrite szwrap32_hi by lia. split; [|lia].
    rewrite <- (Z.mod_add (L - 2 ^ 32) 1 (2 ^ 64)) by lia. rewrite Z.mod_small by lia. lia.
Qed.

Definition ilEx : cfg := ilSx [(addr! (AddrP.f_inflate + 0x110c)); (addr! (AddrP.f_inflate + 0x1150))] [].

Section ExtW.
  Variable v : icv.
  Hypothesis C : ictx v.

  (** the registers at + 0x1114 / + 0x1158 (after the head check), s11 = copy *)
  Definition EXR (r : iregs) (copy : Z) (R : bvmap 5 word) : Prop :=
    LFIX v R
    /\ getr R 18 = zw (ir_have r) /\ getr R 19 = zw (cv_P0 v + ir_put r) /\ getr R 1 = zw (ir_left r)
    /\ getr R 23 = zw (ir_hold r) /\ getr R 24 = zw (ir_bits r) /\ getr R 27 = zw (cv_I0 v + ir_next r)
    /\ getr R 26 = zw copy.
  Definition exr_pins : list (Z * expr) := arm_pins ++ [(26, EVar 45%nat)].

  Ltac reg_close HR1 Hfr :=
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G; rewrite ?szwrap32_small by lia;
              first [ reflexivity | apply zw_neg_mod | f_equal; lia | match goal with |- ?GG => idtac "EX REG" GG end ] end
          | match goal with |- ?GG => idtac "EX CLOSE LEFT" GG end ].

  (** FEXTRA clear: + 0xf74 .. + 0x1178 .. + 0x1184 (length := 0, mode := NAME) *)
  Lemma ex_skip : forall s c r R M,
    Z.land (is_flags s) 1024 = 0 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom)
        (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x117c)))
           (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16186)) s6p_rom)
      /\ LFIX v R1 /\ LVARS v (mkW s c r) R1.
  Proof using C.
    intros s c r R M Hf HM HF HV RI.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P25 & P10 & P11 & P21 & P31 & P29 & P24 & P19 & P9 & P18 & P1 & P22 & P23 & P26).
    pose proof (is6p_flags_h _ _ _ _ Msc) as C24.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    assert (Hf' : Z.land (is_flags s mod 2 ^ 32) 1024 = 0) by (rewrite land_mod32_m by lia; exact Hf).
    arm_symex_open ilS 12%nat [true] [RVal (EVar 45%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 32)] v r [is_flags s mod 2 ^ 32] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom) R1 HR1 Hfr Hms.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXS LEFT" G end.
    exists R1. split; [by_run Hms|].
    unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.

  (** FEXTRA set, have = 0, length <> 0: + 0x1174 to the leave (+ 0x1b70) *)
  Lemma ex_zleave : forall s c r R M,
    Z.land (is_flags s) 1024 <> 0 -> ir_have r = 0 -> is_length s <> 0 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom) (mkst R1 (Z_to_bv 64 pc6p_leave) M s6p_rom)
      /\ LREG_leave v (mkW s c r) R1.
  Proof using C.
    intros s c r R M Hf Hh Hl Hlr HM HRC HF HV RI. pose proof (sz32_cases _ Hlr) as SZ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_retc HRC. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P25 & P10 & P11 & P21 & P31 & P29 & P24 & P19 & P9 & P18 & P1 & P22 & P23 & P26).
    pose proof (is6p_flags_h _ _ _ _ Msc) as C24. pose proof (is6p_length_h _ _ _ _ Msc) as C92.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    assert (Hf' : Z.land (is_flags s mod 2 ^ 32) 1024 <> 0) by (rewrite land_mod32_m by lia; exact Hf).
    arm_symex_open ilS 16%nat [false; false; true; true] [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32); (47%nat, 2 ^ 64)] v r [is_flags s mod 2 ^ 32; is_length s; ir_ret r mod 2 ^ 64] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom) R1 HR1 Hfr Hms.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXZL LEFT" G end.
    exists R1. split; [by_run Hms|].
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.

  (** FEXTRA set, length = 0: + 0xf74 .. + 0x1174 .. + 0x1184 (length := 0, mode := NAME) *)
  Lemma ex_zname : forall s c r R M,
    Z.land (is_flags s) 1024 <> 0 -> is_length s = 0 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom)
        (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x117c)))
           (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16186)) s6p_rom)
      /\ LFIX v R1 /\ LVARS v (mkW s c r) R1.
  Proof using C.
    intros s c r R M Hf Hl HM HF HV RI.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P25 & P10 & P11 & P21 & P31 & P29 & P24 & P19 & P9 & P18 & P1 & P22 & P23 & P26).
    pose proof (is6p_flags_h _ _ _ _ Msc) as C24. pose proof (is6p_length_h _ _ _ _ Msc) as C92. rewrite Hl in C92.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    assert (Hf' : Z.land (is_flags s mod 2 ^ 32) 1024 <> 0) by (rewrite land_mod32_m by lia; exact Hf).
    destruct (Z.eq_dec (ir_have r) 0) as [H0 | H1].
    - arm_symex_open ilS 16%nat [false; false; true; false] [RVal (EVar 45%nat); RVal (ELit 0)] (@nil (Z * expr))
        [(45%nat, 2 ^ 32)] v r [is_flags s mod 2 ^ 32] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom) R1 HR1 Hfr Hms.
      5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXZN0 LEFT" G end.
      exists R1. split; [by_run Hms|].
      unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
    - arm_symex_open ilS 16%nat [false; true; true; false] [RVal (EVar 45%nat); RVal (ELit 0)] (@nil (Z * expr))
        [(45%nat, 2 ^ 32)] v r [is_flags s mod 2 ^ 32] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom) R1 HR1 Hfr Hms.
      5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXZN1 LEFT" G end.
      exists R1. split; [by_run Hms|].
      unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.

  (** FEXTRA set, copy <> 0: + 0xf74 .. + 0x1114 (head NULL), s11 = copy, a2 = the flags word *)
  Lemma ex_pre : forall s c r R M,
    Z.land (is_flags s) 1024 <> 0 -> ex_copy s r <> 0 -> cv_hd v = 0 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x110c))) M s6p_rom)
      /\ EXR r (ex_copy s r) R1 /\ getr R1 12 = zw (is_flags s mod 2 ^ 32).
  Proof using C.
    intros s c r R M Hf Hc Hhd Hlr HM HF HV RI. pose proof (sz32_cases _ Hlr) as SZ.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P25 & P10 & P11 & P21 & P31 & P29 & P24 & P19 & P9 & P18 & P1 & P22 & P23 & P26).
    pose proof (is6p_flags_h _ _ _ _ Msc) as C24. pose proof (is6p_length_h _ _ _ _ Msc) as C92.
    pose proof (is6p_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    assert (Hf' : Z.land (is_flags s mod 2 ^ 32) 1024 <> 0) by (rewrite land_mod32_m by lia; exact Hf).
    unfold ex_copy in *.
    destruct (Z.ltb_spec (ir_have r) (is_length s)) as [LT | GE].
    - (* copy = have: `bltu length, have` not taken *)
      arm_symex_open ilEx 16%nat [false; false; false; true] [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (ELit 0)] (@nil (Z * expr))
        [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32)] v r [is_flags s mod 2 ^ 32; is_length s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom) R1 HR1 Hfr Hms.
      5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXP0 LEFT" G end.
      exists R1. split; [by_run Hms|].
      unfold EXR, LFIX, INF_FRAME. reg_close HR1 Hfr.
    - destruct (Z.eq_dec (is_length s) (ir_have r)) as [EQ | NE].
      + (* copy = length = have: not taken *)
        arm_symex_open ilEx 16%nat [false; false; false; true] [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (ELit 0)] (@nil (Z * expr))
          [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32)] v r [is_flags s mod 2 ^ 32; is_length s] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom) R1 HR1 Hfr Hms.
        5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        all: try arm_side.
        all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXP1 LEFT" G end.
        exists R1. split; [by_run Hms|].
        unfold EXR, LFIX, INF_FRAME. reg_close HR1 Hfr.
      + (* copy = length < have: taken *)
        arm_symex_open ilEx 16%nat [false; true; false; true] [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (ELit 0)] (@nil (Z * expr))
          [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32)] v r [is_flags s mod 2 ^ 32; is_length s] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom) R1 HR1 Hfr Hms.
        5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        all: try arm_side.
        all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXP2 LEFT" G end.
        exists R1. split; [by_run Hms|].
        unfold EXR, LFIX, INF_FRAME. reg_close HR1 Hfr.
  Qed.
End ExtW.
End FXG.
