(*         (P2-E13,           ): the P twin of                  (          /           , E13): EXTRA's code on the dsl
   plain image (inflate + 0xf74,                             over        's rename draft) with a gz_header
   (cv_hd v = H <> 0) when bytes are taken (copy <> 0).        's InflGzExt1p up to the head check (+ 0xf94), then:
   head->extra NULL (exh_none) or len = extra_len - length >= extra_max (exh_big) go to + 0x1114 with the header
   untouched; otherwise `mv s0, ra` and the `jal memcpy` at + 0x10f8 (exh_call: dest = extra + len, src = next,
   n = ex_n). P has no UBSan guard here; ra (left) lives in s0 across the call. *)
(*             (              ,      speed fix,           ; statements unchanged, proof text only): step 1 cleanup ::= idtac
   (local); each symbolic run in its own bullet and sentence, with symex's five side conditions in separate sentences
   (text-local symex_open / arm_symex_open, the form of          's Ifw1 41f24d76); step 2: the flags premise Hf cleared
   once Hf' (its mod 2^32 form, the one the runs use) is derived; the three Section lemmas pinned Proof using fx v C (their
   arity as built in      ). Second edition (      ): exh_call's Qed (1.9-2.5 s u cold) split by its `bltu length, have`
   case into the helper lemmas exh_call_c0 / c1 / c2 (exh_call's statement + the case premise), exh_call by the case split. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvKit InflateInvRun GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import IS6hp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6bp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflA_Check1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExtMp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExt1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdExtMp.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(*      (           , the method of          's Ifw1         ): SymEx2Tac.symex with its five side-condition assertions left
   OPEN as goals 1-5 (scs, pins, vb, fb, sok); the main branch (symex_sound, R HR Hfr Hms) is finished in the same sentence.
   ob_sc .. ob_sok are the tactics symex runs in those assert branches, word for word; a caller proves them in separate
   sentences, last goal first. arm_symex_open is InflArmLib6p.arm_symex (arm_symexP arm_pins) word for word over symex_open.
   The engine is unchanged. *)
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
Local Ltac arm_symex_open C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  let pins := eval vm_compute in (arm_pins ++ xpins) in
  let vb := eval vm_compute in (arm_vb ++ xvb) in
  let pv := eval cbn [arm_pvals app] in (arm_pvals v r ++ xvals) in
  symex_open DPImg.psegs C fuel dirs rds pins vb NoRegions pv rvals Fam F0' ms R HR Hfr Hms.
Ltac exh_open_hrep6 HH :=
  destruct HH as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & Ctext & Ctime & Cxfl & Cos & Cext & Cxl & Cxm & Cnm & Cnmm & Ccm
                  & Ccmm & Chcrc & Cdone & Rtime & Rxl & Rxm & Rnmm & Rcmm & Rtext & Rxfl & Ros & Rhcrc & Rdone & Bx & Bn & Bc).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** (U's UBSan pointer-overflow guard; P has none, kept for the side tactic) *)
Lemma exh_lnot64 : forall p, 0 <= p < 2 ^ 64 -> Z.lxor p (-1) mod 2 ^ 64 = 2 ^ 64 - 1 - p.
Proof.
  intros p Hp. rewrite Z.lxor_m1_r, Z.lnot_eq_pred_opp. rewrite <- (Z.mod_add _ 1 (2 ^ 64)) by lia.
  rewrite Z.mod_small by lia. lia.
Qed.

(** `subw` then `bgeu` / `bltu`: the sign-extended 32-bit word against its unsigned value *)
Lemma exh_sz_cases : forall x,
  (szwrap 32 x mod 2 ^ 64 = wrap32 x /\ wrap32 x < 2 ^ 31) \/ (szwrap 32 x mod 2 ^ 64 = wrap32 x - 2 ^ 32 + 2 ^ 64 /\ 2 ^ 31 <= wrap32 x).
Proof.
  intros x. rewrite wrap32_mod.
  assert (E : szwrap 32 x = szwrap 32 (x mod 2 ^ 32)) by (unfold szwrap; rewrite Zplus_mod_idemp_l; reflexivity).
  rewrite E. apply sz32_cases. apply Z.mod_pos_bound. lia.
Qed.

(** the branches after the extra loads: `bgeu len, max` not taken, `bltu max, len + copy` either way *)
Lemma exh_b7 : forall e m, 0 <= e mod 2 ^ 32 < m -> m < 2 ^ 31 -> szwrap 32 e mod 2 ^ 64 < m.
Proof. intros e m H1 H2. pose proof (exh_sz_cases e) as SZ. rewrite wrap32_mod in SZ. lia. Qed.
Lemma exh_add_mod : forall e X m, 0 <= e mod 2 ^ 32 < m -> m < 2 ^ 16 -> 0 <= X < 2 ^ 31 -> (e + X) mod 2 ^ 32 = e mod 2 ^ 32 + X.
Proof. intros e X m H1 H2 H3. rewrite <- Zplus_mod_idemp_l. apply Z.mod_small. lia. Qed.
Lemma exh_b9_ov : forall e X m, 0 <= e mod 2 ^ 32 < m -> m < 2 ^ 16 -> 0 <= X < 2 ^ 31 -> m < e mod 2 ^ 32 + X ->
  m < szwrap 32 (e + X) mod 2 ^ 64.
Proof.
  intros e X m H1 H2 H3 H4. pose proof (exh_sz_cases (e + X)) as SZ. rewrite wrap32_mod in SZ.
  pose proof (exh_add_mod e X m H1 H2 H3) as E. lia.
Qed.
Lemma exh_b9_no : forall e X m, 0 <= e mod 2 ^ 32 < m -> m < 2 ^ 16 -> 0 <= X < 2 ^ 31 -> e mod 2 ^ 32 + X <= m ->
  szwrap 32 (e + X) mod 2 ^ 64 <= m.
Proof.
  intros e X m H1 H2 H3 H4. pose proof (exh_sz_cases (e + X)) as SZ. rewrite wrap32_mod in SZ.
  pose proof (exh_add_mod e X m H1 H2 H3) as E. lia.
Qed.
(** memcpy's n on the clamped path: the low word of max - len *)
Lemma exh_n_mod : forall m e, 0 <= e mod 2 ^ 32 < m -> m < 2 ^ 32 -> (m - e) mod 2 ^ 32 = m - e mod 2 ^ 32.
Proof. intros m e H1 H2. rewrite <- Zminus_mod_idemp_r. apply Z.mod_small. lia. Qed.

Ltac exh_sides :=
  try (rewrite exh_lnot64 by lia; lia); try (apply exh_b7; lia); try (apply exh_b9_ov; lia); try (apply exh_b9_no; lia).

Section ExtH.
  Variable v : icv.
  Hypothesis C : ictx v.

  (** the registers at the memcpy call that it keeps (callee-saved): LFIX's sp / s9 / s5 / s8 / s3 / gp / tp, the
      loop variables, left in s0 (`mv s0, ra`) and copy in s11 *)
  Definition EXRc (r : iregs) (copy : Z) (R : bvmap 5 word) : Prop :=
    getr R 2 = zw (cv_sp v - INF_FRAME) /\ getr R 8 = zw (cv_S v) /\ getr R 22 = zw (cv_S v + 168)
    /\ getr R 25 = zw AddrP.a_inflate_1 /\ getr R 20 = zw 16209
    /\ getr R 3 = getr (cv_R0 v) 3 /\ getr R 4 = getr (cv_R0 v) 4
    /\ getr R 18 = zw (ir_have r) /\ getr R 19 = zw (cv_P0 v + ir_put r) /\ getr R 9 = zw (ir_left r)
    /\ getr R 23 = zw (ir_hold r) /\ getr R 24 = zw (ir_bits r) /\ getr R 27 = zw (cv_I0 v + ir_next r)
    /\ getr R 26 = zw copy.

  Ltac reg_close HR1 Hfr :=
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G; rewrite ?szwrap32_small by lia;
              first [ reflexivity | apply zw_neg_mod | (rewrite exh_n_mod by lia; reflexivity) | f_equal; lia
                    | match goal with |- ?GG => idtac "EXH REG" GG end ] end
          | match goal with |- ?GG => idtac "EXH CLOSE LEFT" GG end ].

  Ltac exh_open HM HF HV RI HH :=
    open_ictx C; open_lmem HM; open_fix HF; open_vars HV; open_rinv RI; unfold mapped in *;
    let HH' := fresh in pose proof HH as HH'; exh_open_hrep6 HH'.

  (** head->extra NULL: + 0xf74 .. the head and extra loads .. + 0x1114 *)
  Lemma exh_none : forall s c r R M hb g,
    Z.land (is_flags s) 1024 <> 0 -> ex_copy s r <> 0 -> cv_hd v <> 0 -> hrep6 M (cv_hd v) hb g -> gzh_extra g = None ->
    0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom)
                      (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x110c))) M s6p_rom)
      /\ EXR v r (ex_copy s r) R1 /\ getr R1 12 = zw (is_flags s mod 2 ^ 32).
  Proof using fx v C.
    intros s c r R M hb g Hf Hc Hhd HH Ex Hlr HM HF HV RI. pose proof (sz32_cases _ Hlr) as SZ.
    exh_open HM HF HV RI HH. rewrite Ex in Cext. cbn [optr] in Cext.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P25 & P10 & P11 & P21 & P31 & P29 & P24 & P19 & P9 & P18 & P1 & P22 & P23 & P26).
    pose proof (is6p_flags_h _ _ _ _ Msc) as C24. pose proof (is6p_length_h _ _ _ _ Msc) as C92.
    pose proof (is6p_head_h _ _ _ _ Msc) as C48.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    assert (Hf' : Z.land (is_flags s mod 2 ^ 32) 1024 <> 0) by (rewrite land_mod32_m by lia; exact Hf).
    clear Hf. (*      step 2: Hf is used only for Hf'; lia would case-split it in every side goal *)
    unfold ex_copy in *.
    (*       one run per bullet, symex's five side conditions in separate sentences (symex_open above) *)
    destruct (Z.ltb_spec (ir_have r) (is_length s)) as [LT | GE];
      [| destruct (Z.eq_dec (is_length s) (ir_have r)) as [EQ | NE]].
    - arm_symex_open ilEx 20%nat [false; false; false; false; true]
        [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (ELit 0)] (@nil (Z * expr))
        [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32); (47%nat, 2 ^ 63)] v r [is_flags s mod 2 ^ 32; is_length s; cv_hd v] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom) R1 HR1 Hfr Hms.
      5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXHN LEFT" G end.
      all: exists R1; split; [by_run Hms|]; unfold EXR, LFIX, INF_FRAME; reg_close HR1 Hfr.
    - arm_symex_open ilEx 20%nat [false; false; false; false; true]
        [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (ELit 0)] (@nil (Z * expr))
        [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32); (47%nat, 2 ^ 63)] v r [is_flags s mod 2 ^ 32; is_length s; cv_hd v] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom) R1 HR1 Hfr Hms.
      5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXHN LEFT" G end.
      all: exists R1; split; [by_run Hms|]; unfold EXR, LFIX, INF_FRAME; reg_close HR1 Hfr.
    - arm_symex_open ilEx 20%nat [false; true; false; false; true]
        [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (ELit 0)] (@nil (Z * expr))
        [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32); (47%nat, 2 ^ 63)] v r [is_flags s mod 2 ^ 32; is_length s; cv_hd v] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom) R1 HR1 Hfr Hms.
      5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXHN LEFT" G end.
      all: exists R1; split; [by_run Hms|]; unfold EXR, LFIX, INF_FRAME; reg_close HR1 Hfr.
  Qed.

  (** head->extra present, len = extra_len - length >= extra_max: + 0xf74 .. `bgeu len, max` .. + 0x1114 *)
  Lemma exh_big : forall s c r R M hb g l,
    Z.land (is_flags s) 1024 <> 0 -> ex_copy s r <> 0 -> cv_hd v <> 0 -> hrep6 M (cv_hd v) hb g -> gzh_extra g = Some l ->
    gzh_extra_max g <= zlength l -> gzh_extra_max g <= wrap32 (gzh_extra_len g - is_length s) ->
    0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom)
                      (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x110c))) M s6p_rom)
      /\ EXR v r (ex_copy s r) R1 /\ getr R1 12 = zw (is_flags s mod 2 ^ 32).
  Proof using fx v C.
    intros s c r R M hb g l Hf Hc Hhd HH Ex Hfit Hbig Hlr HM HF HV RI. pose proof (sz32_cases _ Hlr) as SZ.
    pose proof (exh_sz_cases (gzh_extra_len g - is_length s)) as SZL.
    exh_open HM HF HV RI HH. rewrite Ex in Cext, Bx. cbn [optr obuf6] in Cext, Bx.
    destruct Bx as (Bp0 & Bp1 & Bp2 & Bpoff & Bpf & Bpc & Bpm).
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P25 & P10 & P11 & P21 & P31 & P29 & P24 & P19 & P9 & P18 & P1 & P22 & P23 & P26).
    pose proof (is6p_flags_h _ _ _ _ Msc) as C24. pose proof (is6p_length_h _ _ _ _ Msc) as C92.
    pose proof (is6p_head_h _ _ _ _ Msc) as C48.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    assert (Hf' : Z.land (is_flags s mod 2 ^ 32) 1024 <> 0) by (rewrite land_mod32_m by lia; exact Hf).
    clear Hf. (*      step 2: Hf is used only for Hf'; lia would case-split it in every side goal *)
    unfold ex_copy in *.
    (*       one run per bullet, symex's five side conditions in separate sentences (symex_open above) *)
    destruct (Z.ltb_spec (ir_have r) (is_length s)) as [LT | GE];
      [| destruct (Z.eq_dec (is_length s) (ir_have r)) as [EQ | NE]].
    - arm_symex_open ilEx 24%nat [false; false; false; false; false; true]
        [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat)]
        (@nil (Z * expr)) [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32); (47%nat, 2 ^ 63); (48%nat, 2 ^ 63); (49%nat, 2 ^ 32); (50%nat, 2 ^ 16)] v r
        [is_flags s mod 2 ^ 32; is_length s; cv_hd v; hb_x hb; gzh_extra_len g; gzh_extra_max g] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom) R1 HR1 Hfr Hms.
      5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXHB LEFT" G end.
      all: exists R1; split; [by_run Hms|]; unfold EXR, LFIX, INF_FRAME; reg_close HR1 Hfr.
    - arm_symex_open ilEx 24%nat [false; false; false; false; false; true]
        [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat)]
        (@nil (Z * expr)) [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32); (47%nat, 2 ^ 63); (48%nat, 2 ^ 63); (49%nat, 2 ^ 32); (50%nat, 2 ^ 16)] v r
        [is_flags s mod 2 ^ 32; is_length s; cv_hd v; hb_x hb; gzh_extra_len g; gzh_extra_max g] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom) R1 HR1 Hfr Hms.
      5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXHB LEFT" G end.
      all: exists R1; split; [by_run Hms|]; unfold EXR, LFIX, INF_FRAME; reg_close HR1 Hfr.
    - arm_symex_open ilEx 24%nat [false; true; false; false; false; true]
        [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat)]
        (@nil (Z * expr)) [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32); (47%nat, 2 ^ 63); (48%nat, 2 ^ 63); (49%nat, 2 ^ 32); (50%nat, 2 ^ 16)] v r
        [is_flags s mod 2 ^ 32; is_length s; cv_hd v; hb_x hb; gzh_extra_len g; gzh_extra_max g] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom) R1 HR1 Hfr Hms.
      5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXHB LEFT" G end.
      all: exists R1; split; [by_run Hms|]; unfold EXR, LFIX, INF_FRAME; reg_close HR1 Hfr.
  Qed.

  (*      (           ): exh_call's Qed held all six runs (1.9-2.5 s u); each `bltu length, have` case is proved in its
     own lemma below (exh_call's preamble, destruct and that case's block word for word), and exh_call by the case split. *)
  Lemma exh_call_c0 : forall s c r R M hb g l,
    Z.land (is_flags s) 1024 <> 0 -> ex_copy s r <> 0 -> cv_hd v <> 0 -> hrep6 M (cv_hd v) hb g -> gzh_extra g = Some l ->
    gzh_extra_max g <= zlength l -> wrap32 (gzh_extra_len g - is_length s) < gzh_extra_max g ->
    0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    ir_have r < is_length s ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom)
                      (mkst R1 (Z_to_bv 64 AddrP.f_memcpy) M s6p_rom)
      /\ EXRc r (ex_copy s r) R1 /\ getr R1 1 = zw (addr! (AddrP.f_inflate + 0x10f4))
      /\ getr R1 10 = zw (hb_x hb + wrap32 (gzh_extra_len g - is_length s))
      /\ getr R1 11 = zw (cv_I0 v + ir_next r) /\ getr R1 12 = zw (ex_n s (ex_copy s r) g).
  Proof using fx v C.
    intros s c r R M hb g l Hf Hc Hhd HH Ex Hfit Hsm Hlr HM HF HV RI HK. pose proof (sz32_cases _ Hlr) as SZ.
    exh_open HM HF HV RI HH. rewrite Ex in Cext, Bx. cbn [optr obuf6] in Cext, Bx.
    destruct Bx as (Bp0 & Bp1 & Bp2 & Bpoff & Bpf & Bpc & Bpm).
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P25 & P10 & P11 & P21 & P31 & P29 & P24 & P19 & P9 & P18 & P1 & P22 & P23 & P26).
    pose proof (is6p_flags_h _ _ _ _ Msc) as C24. pose proof (is6p_length_h _ _ _ _ Msc) as C92.
    pose proof (is6p_head_h _ _ _ _ Msc) as C48.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    assert (Hf' : Z.land (is_flags s mod 2 ^ 32) 1024 <> 0) by (rewrite land_mod32_m by lia; exact Hf).
    clear Hf. (*      step 2: Hf is used only for Hf'; lia would case-split it in every side goal *)
    unfold ex_n, ex_copy in *. cbv zeta. rewrite !wrap32_mod in *.
    assert (Hxm : gzh_extra_max g < 2 ^ 16) by lia.
    assert (Hl0 : 0 <= (gzh_extra_len g - is_length s) mod 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    assert (Hh31 : ir_have r < 2 ^ 31) by lia.
    (*       one run per bullet, symex's five side conditions in separate sentences (symex_open above) *)
    destruct (Z.ltb_spec (ir_have r) (is_length s)) as [LT | GE];
      [| destruct (Z.eq_dec (is_length s) (ir_have r)) as [EQ | NE]]; cbv iota in Hc |- *.
    - (* copy = have: `bltu length, have` not taken *)
      rewrite (Z.mod_small ((gzh_extra_len g - is_length s) mod 2 ^ 32 + ir_have r)) by lia.
      destruct (Z.ltb_spec (gzh_extra_max g) ((gzh_extra_len g - is_length s) mod 2 ^ 32 + ir_have r)) as [OV | NO]; cbv iota.
      + arm_symex_open (ilSx [AddrP.f_memcpy] []) 40%nat [false; false; false; false; false; false; true]
          [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat)]
          (@nil (Z * expr)) [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32); (47%nat, 2 ^ 63); (48%nat, 2 ^ 63); (49%nat, 2 ^ 32); (50%nat, 2 ^ 16)] v r
          [is_flags s mod 2 ^ 32; is_length s; cv_hd v; hb_x hb; gzh_extra_len g; gzh_extra_max g] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom) R1 HR1 Hfr Hms.
        5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        all: try arm_side.
        all: exh_sides.
        all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXHC0 LEFT" G end.
        all: exists R1; split; [by_run Hms|]; unfold EXRc, INF_FRAME; reg_close HR1 Hfr.
      + arm_symex_open (ilSx [AddrP.f_memcpy] []) 40%nat [false; false; false; false; false; false; false]
          [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat)]
          (@nil (Z * expr)) [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32); (47%nat, 2 ^ 63); (48%nat, 2 ^ 63); (49%nat, 2 ^ 32); (50%nat, 2 ^ 16)] v r
          [is_flags s mod 2 ^ 32; is_length s; cv_hd v; hb_x hb; gzh_extra_len g; gzh_extra_max g] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom) R1 HR1 Hfr Hms.
        5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        all: try arm_side.
        all: exh_sides.
        all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXHC0 LEFT" G end.
        all: exists R1; split; [by_run Hms|]; unfold EXRc, INF_FRAME; reg_close HR1 Hfr.
    - exfalso; clear - HK GE; lia.
    - exfalso; clear - HK GE; lia.
  Qed.

  Lemma exh_call_c1 : forall s c r R M hb g l,
    Z.land (is_flags s) 1024 <> 0 -> ex_copy s r <> 0 -> cv_hd v <> 0 -> hrep6 M (cv_hd v) hb g -> gzh_extra g = Some l ->
    gzh_extra_max g <= zlength l -> wrap32 (gzh_extra_len g - is_length s) < gzh_extra_max g ->
    0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    is_length s <= ir_have r /\ is_length s = ir_have r ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom)
                      (mkst R1 (Z_to_bv 64 AddrP.f_memcpy) M s6p_rom)
      /\ EXRc r (ex_copy s r) R1 /\ getr R1 1 = zw (addr! (AddrP.f_inflate + 0x10f4))
      /\ getr R1 10 = zw (hb_x hb + wrap32 (gzh_extra_len g - is_length s))
      /\ getr R1 11 = zw (cv_I0 v + ir_next r) /\ getr R1 12 = zw (ex_n s (ex_copy s r) g).
  Proof using fx v C.
    intros s c r R M hb g l Hf Hc Hhd HH Ex Hfit Hsm Hlr HM HF HV RI HK. pose proof (sz32_cases _ Hlr) as SZ.
    exh_open HM HF HV RI HH. rewrite Ex in Cext, Bx. cbn [optr obuf6] in Cext, Bx.
    destruct Bx as (Bp0 & Bp1 & Bp2 & Bpoff & Bpf & Bpc & Bpm).
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P25 & P10 & P11 & P21 & P31 & P29 & P24 & P19 & P9 & P18 & P1 & P22 & P23 & P26).
    pose proof (is6p_flags_h _ _ _ _ Msc) as C24. pose proof (is6p_length_h _ _ _ _ Msc) as C92.
    pose proof (is6p_head_h _ _ _ _ Msc) as C48.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    assert (Hf' : Z.land (is_flags s mod 2 ^ 32) 1024 <> 0) by (rewrite land_mod32_m by lia; exact Hf).
    clear Hf. (*      step 2: Hf is used only for Hf'; lia would case-split it in every side goal *)
    unfold ex_n, ex_copy in *. cbv zeta. rewrite !wrap32_mod in *.
    assert (Hxm : gzh_extra_max g < 2 ^ 16) by lia.
    assert (Hl0 : 0 <= (gzh_extra_len g - is_length s) mod 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    assert (Hh31 : ir_have r < 2 ^ 31) by lia.
    (*       one run per bullet, symex's five side conditions in separate sentences (symex_open above) *)
    destruct (Z.ltb_spec (ir_have r) (is_length s)) as [LT | GE];
      [| destruct (Z.eq_dec (is_length s) (ir_have r)) as [EQ | NE]]; cbv iota in Hc |- *.
    - exfalso; clear - HK LT; lia.
    - (* copy = length = have: not taken; the goal's copy is length, the machine's s10 is have *)
      rewrite (Z.mod_small ((gzh_extra_len g - is_length s) mod 2 ^ 32 + is_length s)) by lia.
      destruct (Z.ltb_spec (gzh_extra_max g) ((gzh_extra_len g - is_length s) mod 2 ^ 32 + is_length s)) as [OV | NO]; cbv iota.
      + arm_symex_open (ilSx [AddrP.f_memcpy] []) 40%nat [false; false; false; false; false; false; true]
          [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat)]
          (@nil (Z * expr)) [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32); (47%nat, 2 ^ 63); (48%nat, 2 ^ 63); (49%nat, 2 ^ 32); (50%nat, 2 ^ 16)] v r
          [is_flags s mod 2 ^ 32; is_length s; cv_hd v; hb_x hb; gzh_extra_len g; gzh_extra_max g] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom) R1 HR1 Hfr Hms.
        5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        all: try arm_side.
        all: exh_sides.
        all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXHC1 LEFT" G end.
        all: exists R1; split; [by_run Hms|]; unfold EXRc, INF_FRAME; reg_close HR1 Hfr.
      + arm_symex_open (ilSx [AddrP.f_memcpy] []) 40%nat [false; false; false; false; false; false; false]
          [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat)]
          (@nil (Z * expr)) [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32); (47%nat, 2 ^ 63); (48%nat, 2 ^ 63); (49%nat, 2 ^ 32); (50%nat, 2 ^ 16)] v r
          [is_flags s mod 2 ^ 32; is_length s; cv_hd v; hb_x hb; gzh_extra_len g; gzh_extra_max g] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom) R1 HR1 Hfr Hms.
        5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        all: try arm_side.
        all: exh_sides.
        all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXHC1 LEFT" G end.
        all: exists R1; split; [by_run Hms|]; unfold EXRc, INF_FRAME; reg_close HR1 Hfr.
    - exfalso; clear - HK NE; lia.
  Qed.

  Lemma exh_call_c2 : forall s c r R M hb g l,
    Z.land (is_flags s) 1024 <> 0 -> ex_copy s r <> 0 -> cv_hd v <> 0 -> hrep6 M (cv_hd v) hb g -> gzh_extra g = Some l ->
    gzh_extra_max g <= zlength l -> wrap32 (gzh_extra_len g - is_length s) < gzh_extra_max g ->
    0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    is_length s <= ir_have r /\ is_length s <> ir_have r ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom)
                      (mkst R1 (Z_to_bv 64 AddrP.f_memcpy) M s6p_rom)
      /\ EXRc r (ex_copy s r) R1 /\ getr R1 1 = zw (addr! (AddrP.f_inflate + 0x10f4))
      /\ getr R1 10 = zw (hb_x hb + wrap32 (gzh_extra_len g - is_length s))
      /\ getr R1 11 = zw (cv_I0 v + ir_next r) /\ getr R1 12 = zw (ex_n s (ex_copy s r) g).
  Proof using fx v C.
    intros s c r R M hb g l Hf Hc Hhd HH Ex Hfit Hsm Hlr HM HF HV RI HK. pose proof (sz32_cases _ Hlr) as SZ.
    exh_open HM HF HV RI HH. rewrite Ex in Cext, Bx. cbn [optr obuf6] in Cext, Bx.
    destruct Bx as (Bp0 & Bp1 & Bp2 & Bpoff & Bpf & Bpc & Bpm).
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P25 & P10 & P11 & P21 & P31 & P29 & P24 & P19 & P9 & P18 & P1 & P22 & P23 & P26).
    pose proof (is6p_flags_h _ _ _ _ Msc) as C24. pose proof (is6p_length_h _ _ _ _ Msc) as C92.
    pose proof (is6p_head_h _ _ _ _ Msc) as C48.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    assert (Hf' : Z.land (is_flags s mod 2 ^ 32) 1024 <> 0) by (rewrite land_mod32_m by lia; exact Hf).
    clear Hf. (*      step 2: Hf is used only for Hf'; lia would case-split it in every side goal *)
    unfold ex_n, ex_copy in *. cbv zeta. rewrite !wrap32_mod in *.
    assert (Hxm : gzh_extra_max g < 2 ^ 16) by lia.
    assert (Hl0 : 0 <= (gzh_extra_len g - is_length s) mod 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    assert (Hh31 : ir_have r < 2 ^ 31) by lia.
    (*       one run per bullet, symex's five side conditions in separate sentences (symex_open above) *)
    destruct (Z.ltb_spec (ir_have r) (is_length s)) as [LT | GE];
      [| destruct (Z.eq_dec (is_length s) (ir_have r)) as [EQ | NE]]; cbv iota in Hc |- *.
    - exfalso; clear - HK LT; lia.
    - exfalso; clear - HK EQ; lia.
    - (* copy = length < have: taken *)
      rewrite (Z.mod_small ((gzh_extra_len g - is_length s) mod 2 ^ 32 + is_length s)) by lia.
      destruct (Z.ltb_spec (gzh_extra_max g) ((gzh_extra_len g - is_length s) mod 2 ^ 32 + is_length s)) as [OV | NO]; cbv iota.
      + arm_symex_open (ilSx [AddrP.f_memcpy] []) 40%nat [false; true; false; false; false; false; true]
          [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat)]
          (@nil (Z * expr)) [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32); (47%nat, 2 ^ 63); (48%nat, 2 ^ 63); (49%nat, 2 ^ 32); (50%nat, 2 ^ 16)] v r
          [is_flags s mod 2 ^ 32; is_length s; cv_hd v; hb_x hb; gzh_extra_len g; gzh_extra_max g] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom) R1 HR1 Hfr Hms.
        5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        all: try arm_side.
        all: exh_sides.
        all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXHC2 LEFT" G end.
        all: exists R1; split; [by_run Hms|]; unfold EXRc, INF_FRAME; reg_close HR1 Hfr.
      + arm_symex_open (ilSx [AddrP.f_memcpy] []) 40%nat [false; true; false; false; false; false; false]
          [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat)]
          (@nil (Z * expr)) [(45%nat, 2 ^ 32); (46%nat, 2 ^ 32); (47%nat, 2 ^ 63); (48%nat, 2 ^ 63); (49%nat, 2 ^ 32); (50%nat, 2 ^ 16)] v r
          [is_flags s mod 2 ^ 32; is_length s; cv_hd v; hb_x hb; gzh_extra_len g; gzh_extra_max g] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom) R1 HR1 Hfr Hms.
        5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        all: try arm_side.
        all: exh_sides.
        all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXHC2 LEFT" G end.
        all: exists R1; split; [by_run Hms|]; unfold EXRc, INF_FRAME; reg_close HR1 Hfr.
  Qed.

  (** head->extra present, len < extra_max: + 0xf74 .. UBSan's guard .. the `jal memcpy` at + 0x10f8 *)
  Lemma exh_call : forall s c r R M hb g l,
    Z.land (is_flags s) 1024 <> 0 -> ex_copy s r <> 0 -> cv_hd v <> 0 -> hrep6 M (cv_hd v) hb g -> gzh_extra g = Some l ->
    gzh_extra_max g <= zlength l -> wrap32 (gzh_extra_len g - is_length s) < gzh_extra_max g ->
    0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom)
                      (mkst R1 (Z_to_bv 64 AddrP.f_memcpy) M s6p_rom)
      /\ EXRc r (ex_copy s r) R1 /\ getr R1 1 = zw (addr! (AddrP.f_inflate + 0x10f4))
      /\ getr R1 10 = zw (hb_x hb + wrap32 (gzh_extra_len g - is_length s))
      /\ getr R1 11 = zw (cv_I0 v + ir_next r) /\ getr R1 12 = zw (ex_n s (ex_copy s r) g).
  Proof using fx v C.
    intros s c r R M hb g l Hf Hc Hhd HH Ex Hfit Hsm Hlr HM HF HV RI.
    destruct (Z_lt_le_dec (ir_have r) (is_length s)) as [K | K]; [| destruct (Z.eq_dec (is_length s) (ir_have r)) as [K' | K']].
    - exact (exh_call_c0 s c r R M hb g l Hf Hc Hhd HH Ex Hfit Hsm Hlr HM HF HV RI K).
    - exact (exh_call_c1 s c r R M hb g l Hf Hc Hhd HH Ex Hfit Hsm Hlr HM HF HV RI (conj K K')).
    - exact (exh_call_c2 s c r R M hb g l Hf Hc Hhd HH Ex Hfit Hsm Hlr HM HF HV RI (conj K K')).
  Qed.
End ExtH.
End FXG.
