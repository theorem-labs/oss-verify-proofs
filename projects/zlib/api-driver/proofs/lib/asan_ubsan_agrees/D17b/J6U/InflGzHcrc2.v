(*        (E12,           ): HCRC's body after its NEEDBITS(16) (+ 0x1a20), and its skip path (FHCRC clear, + 0x19ac).
   Machine (inflate + 0x1a20): `lbu a3, wrap; and a3, 4; beqz` (no check: + 0x1a34), `lhu a3, check; bne s6, a3` (mismatch:
   + 0x1aa8), INITBITS, s9 / s8 := a5 / a2, + 0x1a44: `ld a0, head; beqz` (head is NULL in every state SRNGq admits),
   a0 = a1 = a2 = 0, `jal crc32`, then + 0x1a78: ra := 80(sp) (16209), mode := ra - 18 (TYPE), check := 0,
   strm->adler := 0, a3 := s0, a1 := flush, `j + 0x170` (the dispatcher). Mismatch (+ 0x1aa8): strm->msg, mode := ra (BAD),
   s9 / s8 / s2 := a5 / a2 / a4 (no INITBITS), a1 := flush, `j + 0x170`. Skip: + 0x19ac `lwu a1, flags; and a2, a1, 512;
   beqz` straight to + 0x1a44, the registers untouched.
   hcrc_tail walks from the crc32 call to TYPE's code; hcrc_B_ok / hcrc_bad_ok / hcrc_skip_call feed it. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import IS6 InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflA_Check1 InflGzHcrc1 Callee6c.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(*      ENGINE cut (         , the symex_open style;            ): text-local, statement-free Ltac. l1sx_open / l1sx_ob_*
   copied word for word from       's Lib/L1SymSplitE1.v (=          's symex_open / ob_* of G06 Ifw1         , renamed);
   u1sx_cut_<a> / u1sx_go_<a> =       's l1sx_cut_<a> / l1sx_go with Coq's `id` as the conjunct tag (no new Definition);
   J6U front ends l1sx_armP / l1sx_arm = InflArmLib6's arm_symexP / arm_symex over l1sx_open. Engine E1/SymEx2Tac unchanged. *)
(*          's symex_open (Ifw1 41f24d76 l.204-255), renamed *)
Ltac l1sx_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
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

(*          's ob_sc .. ob_sok (Ifw1 41f24d76 l.256-294), renamed *)
Ltac l1sx_ob_sc :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symex_cbn; symex_auto.
Ltac l1sx_ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Ltac l1sx_ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Ltac l1sx_ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Ltac l1sx_ob_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Ltac u1sx_tag := lazymatch goal with |- ?G => change (id G) end.
Ltac u1sx_cut_sc :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symex_cbn; u1sx_tag.
Ltac u1sx_cut_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; u1sx_tag.
Ltac u1sx_cut_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; u1sx_tag.
Ltac u1sx_cut_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; u1sx_tag.
Ltac u1sx_cut_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  u1sx_tag.
Ltac u1sx_go_sc := lazymatch goal with |- id ?G => change G; symex_auto end.
Ltac u1sx_go_pins := lazymatch goal with |- id ?G => change G; symex_auto end.
Ltac u1sx_go_vb := lazymatch goal with |- id ?G => change G; symex_auto end.
Ltac u1sx_go_fb := lazymatch goal with |- id ?G => change G; try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto end.
Ltac u1sx_go_sok := lazymatch goal with |- id ?G => change G; try (split; [lia|]); try (split; [lia|]); symex_auto end.
(* a per-goal side sentence's fast path (ub10: a frame / stream disjointness goal `a <= b \/ c <= d` cost arm_side 1.0-1.7 s
   of failing lia / symex_auto over the whole context before its sep_side): each `sep` fact alone; else the original closer *)
Ltac u1sx_sepfast :=
  lazymatch goal with
  | |- _ <= _ \/ _ <= _ => match goal with H : sep _ _ _ _ |- _ => clear - H; unfold sep in H; lia end
  end.
Ltac l1sx_armP P C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  let pins := eval vm_compute in (P ++ xpins) in
  let vb := eval vm_compute in (arm_vb ++ xvb) in
  let pv := eval cbn [arm_pvals app] in (arm_pvals v r ++ xvals) in
  l1sx_open s6u_segs C fuel dirs rds pins vb NoRegions pv rvals Fam F0' ms R HR Hfr Hms.
Ltac l1sx_arm C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  l1sx_armP arm_pins C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section HcrcBody.
  Variable v : icv.
  Hypothesis C : ictx v.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6_clear M -> ROM M.
  Hypothesis CRCN : crc32_null_run6j ROM.

  Ltac open_fixa HF :=
    let X := fresh in pose proof HF as X; unfold LFIXa, INF_FRAME in X;
    destruct X as (G2 & G27 & G8 & G1 & G3 & G4).
  Ltac open_hcje HJ :=
    let X := fresh in pose proof HJ as X; unfold HCJE in X;
    destruct X as (HF & G11 & G9 & G22 & G15 & G12 & G14); open_fixa HF.

  Definition hcj_pins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (1, ELit 16209); (11, EVar 47%nat);
     (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat);
     (15, EAdd (EVar 43%nat) (EVar 44%nat)); (12, EVar 36%nat); (14, EVar 41%nat)].

  (* the low byte / low half of a wider cell *)
  Lemma cell_lo1_4 : forall mem a x, cell s6u_segs mem a 4 x -> cell s6u_segs mem a 1 x.
  Proof. intros mem a x H. unfold cell in *. rewrite (rdn_firstn s6u_segs mem 4 (zw a) _ 1 H) by lia. rewrite firstn_Z_to_le_bytes by lia. reflexivity. Qed.
  Lemma cell_lo2_8 : forall mem a x, cell s6u_segs mem a 8 x -> cell s6u_segs mem a 2 x.
  Proof. intros mem a x H. unfold cell in *. rewrite (rdn_firstn s6u_segs mem 8 (zw a) _ 2 H) by lia. rewrite firstn_Z_to_le_bytes by lia. reflexivity. Qed.

  (** the registers at the crc32(0, NULL, 0) call (+ 0x1a74's jal) *)
  Definition HCALL (r : iregs) (R : bvmap 5 word) : Prop :=
    getr R 1 = zw (addr! (AddrU.f_inflate + 0x1a6c)) /\ getr R 2 = zw (cv_sp v - 256) /\ getr R 11 = zw 0
    /\ getr R 8 = zw (cv_S v) /\ getr R 18 = zw (cv_ZP v) /\ getr R 9 = zw (cv_P0 v + ir_put r)
    /\ getr R 25 = zw (ir_hold r) /\ getr R 19 = zw (ir_bits r) /\ getr R 23 = zw (ir_have r)
    /\ getr R 26 = zw (cv_I0 v + ir_next r) /\ getr R 3 = getr (cv_R0 v) 3 /\ getr R 4 = getr (cv_R0 v) 4.

  (** the crc32 call, then + 0x1a78 .. the dispatcher .. TYPE's code *)
  Lemma hcrc_tail : forall s c r R M,
    is_mode s = HCRC -> LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) ->
    RINV (cv_NI v) (cv_NO v) r -> HCALL r R ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 AddrU.f_crc32) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r) M (ARun tt (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r)) R' M' pc'.
  Proof.
    intros s c r R M Hmode HM HRC HX RI HC.
    destruct HC as (A1 & A2 & A11 & A27 & A8 & A9 & A22 & A18 & A24 & A25 & A3 & A4).
    open_ictx C. pose proof HM as HM0. open_lmem HM0. open_frame Mfr. open_lx HX. open_rinv RI. unfold mapped in *.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    destruct (CRCN M R (cv_sp v - 256) (zw (addr! (AddrU.f_inflate + 0x1a6c))))
      as (R2 & mem3 & Hms2 & B10 & B2 & Hfr2 & AG & Hgrow).
    { unfold CRC_FR6J; clear - Csp; lia. }
    { clear - Csp; lia. }
    { intros x Hx. apply Mmap_f. unfold CRC_FR6J in Hx. clear - Hx. lia. }
    { apply ROMok. exact Mrod. }
    { apply ret_ok_lit; [lia | reflexivity]. }
    { exact A1. }
    { exact A2. }
    { exact A11. }
    change (reg_get R2 10) with (getr R2 10) in B10. change (reg_get R2 2) with (getr R2 2) in B2.
    assert (AG' : agree_out (SCR v) M mem3).
    { eapply agree_out_weaken; [exact AG|]. intros x Hx. unfold SCR, INF_FRAME, INF_SCRATCH, CRC_FR6J in *. cbn in Hx |- *. clear - Hx. lia. }
    pose proof (LMEM_agree_scratch v C s c r M mem3 HM Hput AG' Hgrow) as HM3.
    pose proof (RETC_agree_scratch v C (mkW s c r) M mem3 HRC AG') as HRC3.
    assert (HF3 : MFRAME v (ir_put r) (ir_put r) M mem3).
    { split; [lia|]. split; [exact Hgrow|].
      intros x N1 N2 N3 N4. rewrite (AG x) by (unfold in_franges, CRC_FR6J, INF_FRAME, INF_SCRATCH in *; cbn; clear - N1; lia); reflexivity. }
    assert (P27 : getr R2 8 = zw (cv_S v)) by (rewrite (Hfr2 (8%bv : reg) eq_refl); exact A27).
    assert (P8 : getr R2 18 = zw (cv_ZP v)) by (rewrite (Hfr2 (18%bv : reg) eq_refl); exact A8).
    assert (P9 : getr R2 9 = zw (cv_P0 v + ir_put r)) by (rewrite (Hfr2 (9%bv : reg) eq_refl); exact A9).
    assert (P22 : getr R2 25 = zw (ir_hold r)) by (rewrite (Hfr2 (25%bv : reg) eq_refl); exact A22).
    assert (P18 : getr R2 19 = zw (ir_bits r)) by (rewrite (Hfr2 (19%bv : reg) eq_refl); exact A18).
    assert (P24 : getr R2 23 = zw (ir_have r)) by (rewrite (Hfr2 (23%bv : reg) eq_refl); exact A24).
    assert (P25 : getr R2 26 = zw (cv_I0 v + ir_next r)) by (rewrite (Hfr2 (26%bv : reg) eq_refl); exact A25).
    assert (P3 : getr R2 3 = getr (cv_R0 v) 3) by (rewrite (Hfr2 (3%bv : reg) eq_refl); exact A3).
    assert (P4 : getr R2 4 = getr (cv_R0 v) 4) by (rewrite (Hfr2 (4%bv : reg) eq_refl); exact A4).
    clear Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Mleftc Moutc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W.
    clear Fsv Fflush Flens Fnlens Fm16224 Fjtab Fbad Fin Fsane Ffl5 Fnext Fwork Fcodes Flenb Fdistb.
    pose proof HM3 as HM3'. open_lmem HM3'. open_frame Mfr. unfold mapped in *.
    (* + 0x1a78 .. + 0x1a9c: ra := 16209, mode := TYPE, check := 0, strm->adler := 0, a3 := s0, a1 := flush, j + 0x170 *)
    l1sx_armP [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (10, ELit 0); (9, EAdd (EVar 37%nat) (EVar 38%nat));
                (25, EVar 40%nat); (19, EVar 41%nat); (23, EVar 36%nat); (26, EAdd (EVar 43%nat) (EVar 44%nat))]
      ilS 20%nat (@nil bool) [RVal (ELit 16209); RVal (EVar 35%nat)] (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
      (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1a6c))) mem3 s6u_rom) R3 HR3 Hfr3 Hms3.
    5: u1sx_cut_sok.
    10: u1sx_go_sok.
    9: u1sx_go_sok.
    8: u1sx_go_sok.
    7: u1sx_go_sok.
    6: u1sx_go_sok.
    5: u1sx_go_sok.
    4: l1sx_ob_fb.
    3: u1sx_cut_vb.
    28: u1sx_go_vb.
    27: u1sx_go_vb.
    26: u1sx_go_vb.
    25: u1sx_go_vb.
    24: u1sx_go_vb.
    23: u1sx_go_vb.
    22: u1sx_go_vb.
    21: u1sx_go_vb.
    20: u1sx_go_vb.
    19: u1sx_go_vb.
    18: u1sx_go_vb.
    17: u1sx_go_vb.
    16: u1sx_go_vb.
    15: u1sx_go_vb.
    14: u1sx_go_vb.
    13: u1sx_go_vb.
    12: u1sx_go_vb.
    11: u1sx_go_vb.
    10: u1sx_go_vb.
    9: u1sx_go_vb.
    8: u1sx_go_vb.
    7: u1sx_go_vb.
    6: u1sx_go_vb.
    5: u1sx_go_vb.
    4: u1sx_go_vb.
    3: u1sx_go_vb.
    2: l1sx_ob_pins.
    1: l1sx_ob_sc.
    2: try (first [ u1sx_sepfast | arm_side ]).
    1: try (first [ u1sx_sepfast | arm_side ]).
    all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "HT3 LEFT" G end.
    set (Ma := wbytes mem3 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16191)) in *.
    set (Mb := wbytes Ma (zw (cv_S v + 40)) (Z_to_le_bytes 8 0)) in *.
    set (Mc := wbytes Mb (zw (cv_ZP v + 96)) (Z_to_le_bytes 8 0)) in *.
    set (s2 := iset_mode (iset_check s icrc32_init) TYPE). set (c2 := icset_adler c icrc32_init).
    assert (HMa : LMEM v (mkW (iset_mode s TYPE) c r) Ma).
    { apply (LMEM_store_scalar v C s c r _ mem3 8 _ HM3); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6_upd_mode_h mem3 (cv_S v) _ s TYPE (lm_sc _ _ _ HM3)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HMb : LMEM v (mkW (iset_check (iset_mode s TYPE) 0) c r) Mb).
    { apply (LMEM_store_scalar v C _ c r _ Ma 40 _ HMa); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6_upd_check_h Ma (cv_S v) _ _ 0 (lm_sc _ _ _ HMa)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HMc : LMEM v (mkW s2 c2 r) Mc).
    { replace s2 with (iset_check (iset_mode s TYPE) 0) by (subst s2; unfold icrc32_init; destruct s; reflexivity).
      exact (LMEM_store_adler v C _ c r Mb 0 HMb Hput). }
    assert (HRC2 : RETC v (mkW s2 c2 r) Mc) by (subst Mc Mb Ma; retc_tower C HRC3).
    pose proof (icset_adler_facts c icrc32_init) as (U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8 & U9 & U10 & U11).
    assert (HX2 : LX v (mkW s2 c2 r)).
    { apply (LX_step0 v s c r s2 c2 r HX NH NB); subst s2 c2; try reflexivity;
        first [exact Xret | rewrite U9; exact Xmsg | live_mode_tac | bk_side]. }
    arm_disp C HMc Hfr3 R4 Hms4 G26 Hfr4.
    exists R4, Mc, (arm6_pc (is_mode s2)). split.
    { eapply msteps_trans; [| exact Hms4]. eapply msteps_trans; [exact Hms2 |]. subst Mc Mb Ma. by_run Hms3. }
    cbn [arm_post]. split; [reflexivity|]. split; [| split].
    - split; [exact HMc|]. split; [exact HRC2|]. split; [exact HX2|].
      unfold LREG_arm, LVARS; cbn [w_r]. split; [lfix_close2 Hfr4 Hfr3 HR3|]. split; [| intros _; exact G26].
      regs_via2 Hfr4 Hfr3; first [assumption | match goal with |- ?G => idtac "HT REG LEFT" G end].
    - unfold same_blocks; cbn [w_s]. subst s2. split; [| split]; first [reflexivity | destruct s; reflexivity].
    - cbn [w_r]. subst Mc Mb Ma.
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      exact HF3.
  Qed.

  (** + 0x1a20 .. the crc32 call: no check (wrap & 4 = 0) or the check matches; INITBITS on the way *)
  Lemma hcrc_B1_ok : forall s c r1 R M,
    cv_hd v = 0 -> (Z.land (is_wrap s) 4 = 0 \/ ir_hold r1 = Z.land (is_check s) 65535) ->
    LMEM v (mkW s c r1) M -> HCJE v (is_flags s mod 2 ^ 32) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1a14))) M s6u_rom) (mkst R1 (Z_to_bv 64 AddrU.f_crc32) M s6u_rom)
      /\ HCALL (irset_bits (irset_hold r1 0) 0) R1.
  Proof.
    intros s c r1 R M Hhd Hok HM HJ RI Hwr Hckr. open_hcje HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    pose proof (is6_wrap_h _ _ _ _ Msc) as C16. pose proof (is6_check_h _ _ _ _ Msc) as C32. pose proof (is6_head_h _ _ _ _ Msc) as C48.
    rewrite Hhd in C48. pose proof (cell_lo1_4 _ _ _ C16) as C16b. pose proof (cell_lo2_8 _ _ _ C32) as C32b.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    pose proof (Z.mod_pos_bound (is_check s) (2 ^ 16) ltac:(lia)) as Hckr16.
    destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [Hw4 | Hw4].
    - (* wrap & 4 = 0: no compare *)
      l1sx_armP hcj_pins ilS 30%nat [true; true] [RVal (EVar 45%nat); RVal (ELit 0)] (@nil (Z * expr))
        [(45%nat, 8); (46%nat, 2 ^ 16); (47%nat, 2 ^ 32)] v r1 [is_wrap s; is_check s mod 2 ^ 16; is_flags s mod 2 ^ 32] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1a14))) M s6u_rom) R1 HR1 Hfr1 Hms1.
      5: l1sx_ob_sok.
      4: l1sx_ob_fb.
      3: u1sx_cut_vb.
      34: u1sx_go_vb.
      33: u1sx_go_vb.
      32: u1sx_go_vb.
      31: u1sx_go_vb.
      30: u1sx_go_vb.
      29: u1sx_go_vb.
      28: u1sx_go_vb.
      27: u1sx_go_vb.
      26: u1sx_go_vb.
      25: u1sx_go_vb.
      24: u1sx_go_vb.
      23: u1sx_go_vb.
      22: u1sx_go_vb.
      21: u1sx_go_vb.
      20: u1sx_go_vb.
      19: u1sx_go_vb.
      18: u1sx_go_vb.
      17: u1sx_go_vb.
      16: u1sx_go_vb.
      15: u1sx_go_vb.
      14: u1sx_go_vb.
      13: u1sx_go_vb.
      12: u1sx_go_vb.
      11: u1sx_go_vb.
      10: u1sx_go_vb.
      9: u1sx_go_vb.
      8: u1sx_go_vb.
      7: u1sx_go_vb.
      6: u1sx_go_vb.
      5: u1sx_go_vb.
      4: u1sx_go_vb.
      3: u1sx_go_vb.
      2: l1sx_ob_pins.
      1: l1sx_ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "HB1w LEFT" G end.
      exists R1. split; [by_run Hms1|].
      symex_reg HR1 (1%bv : reg) as A1. symex_reg HR1 (11%bv : reg) as A11. symex_reg HR1 (25%bv : reg) as A22.
      symex_reg HR1 (19%bv : reg) as A18. symex_reg HR1 (23%bv : reg) as A24. symex_reg HR1 (26%bv : reg) as A25.
      unfold HCALL. repeat match goal with |- _ /\ _ => split end;
        first [ exact A1 | exact A22 | exact A18 | exact A24 | exact A25
              | rewrite A11; reflexivity | rewrite A1; reflexivity | rewrite A22; reflexivity | rewrite A18; reflexivity
              | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end
              | match goal with |- ?G => idtac "HB1w HCALL LEFT" G end ].
    - destruct Hok as [Hok | Hok]; [contradiction|].
      assert (Hck' : ir_hold r1 = is_check s mod 2 ^ 16) by (rewrite Hok; change 65535 with (Z.ones 16); apply Z.land_ones; lia).
      l1sx_armP hcj_pins ilS 30%nat [false; false; true] [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (ELit 0)] (@nil (Z * expr))
        [(45%nat, 8); (46%nat, 2 ^ 16); (47%nat, 2 ^ 32)] v r1 [is_wrap s; is_check s mod 2 ^ 16; is_flags s mod 2 ^ 32] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1a14))) M s6u_rom) R1 HR1 Hfr1 Hms1.
      5: l1sx_ob_sok.
      4: l1sx_ob_fb.
      3: u1sx_cut_vb.
      34: u1sx_go_vb.
      33: u1sx_go_vb.
      32: u1sx_go_vb.
      31: u1sx_go_vb.
      30: u1sx_go_vb.
      29: u1sx_go_vb.
      28: u1sx_go_vb.
      27: u1sx_go_vb.
      26: u1sx_go_vb.
      25: u1sx_go_vb.
      24: u1sx_go_vb.
      23: u1sx_go_vb.
      22: u1sx_go_vb.
      21: u1sx_go_vb.
      20: u1sx_go_vb.
      19: u1sx_go_vb.
      18: u1sx_go_vb.
      17: u1sx_go_vb.
      16: u1sx_go_vb.
      15: u1sx_go_vb.
      14: u1sx_go_vb.
      13: u1sx_go_vb.
      12: u1sx_go_vb.
      11: u1sx_go_vb.
      10: u1sx_go_vb.
      9: u1sx_go_vb.
      8: u1sx_go_vb.
      7: u1sx_go_vb.
      6: u1sx_go_vb.
      5: u1sx_go_vb.
      4: u1sx_go_vb.
      3: u1sx_go_vb.
      2: l1sx_ob_pins.
      1: l1sx_ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "HB1 LEFT" G end.
      exists R1. split; [by_run Hms1|].
      symex_reg HR1 (1%bv : reg) as A1. symex_reg HR1 (11%bv : reg) as A11. symex_reg HR1 (25%bv : reg) as A22.
      symex_reg HR1 (19%bv : reg) as A18. symex_reg HR1 (23%bv : reg) as A24. symex_reg HR1 (26%bv : reg) as A25.
      unfold HCALL. repeat match goal with |- _ /\ _ => split end;
        first [ exact A1 | exact A22 | exact A18 | exact A24 | exact A25
              | rewrite A11; reflexivity | rewrite A1; reflexivity | rewrite A22; reflexivity | rewrite A18; reflexivity
              | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end
              | match goal with |- ?G => idtac "HB1 HCALL LEFT" G end ].
  Qed.

  (** HCRC after NEEDBITS(16), the check passes (or is off): to TYPE *)
  Lemma hcrc_B_ok : forall s c r1 R M,
    is_mode s = HCRC -> cv_hd v = 0 -> (Z.land (is_wrap s) 4 = 0 \/ ir_hold r1 = Z.land (is_check s) 65535) ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> HCJE v (is_flags s mod 2 ^ 32) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1a14))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r1) M
           (ARun tt (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) (irset_bits (irset_hold r1 0) 0))) R' M' pc'.
  Proof.
    intros s c r1 R M Hmode Hhd Hok HM HRC HX HJ RI Hwr Hckr.
    destruct (hcrc_B1_ok s c r1 R M Hhd Hok HM HJ RI Hwr Hckr) as (R1 & Hms1 & HC1).
    assert (RI2 : RINV (cv_NI v) (cv_NO v) (irset_bits (irset_hold r1 0) 0)).
    { clear - RI. destruct RI as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11). destruct r1; cbn in *.
      unfold RINV; cbn; repeat split; lia. }
    set (r2 := irset_bits (irset_hold r1 0) 0) in *.
    assert (HM2 : LMEM v (mkW s c r2) M) by (apply (LMEM_regs v s c r1 c r2 M HM); reflexivity).
    assert (HRC2 : RETC v (mkW s c r2) M) by (eapply RETC_regs; [exact HRC | reflexivity]).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    open_lx HX.
    assert (HX2 : LX v (mkW s c r2))
      by (apply (LX_step0 v s c r1 s c r2 HX NH NB); try reflexivity; first [exact Xlive | exact Xret | exact Xmsg | bk_side]).
    destruct (hcrc_tail s c r2 R1 M Hmode HM2 HRC2 HX2 RI2 HC1) as (R' & M' & pc' & Hms2 & HP).
    exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    apply (arm_post_rebase v s c r1 c r2); [reflexivity | exact HP].
  Qed.

  (** HCRC after NEEDBITS(16), wrap & 4 set and the check fails: BAD *)
  Lemma hcrc_bad_ok : forall s c r1 R M,
    is_mode s = HCRC -> Z.land (is_wrap s) 4 <> 0 -> ir_hold r1 <> Z.land (is_check s) 65535 ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> HCJE v (is_flags s mod 2 ^ 32) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1a14))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r1) M (ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_header_crc_mismatch) r1)) R' M' pc'.
  Proof.
    intros s c r1 R M Hmode Hw4 Hne HM HRC HX HJ RI Hwr Hckr. open_hcje HJ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_lx HX. open_rinv RI. unfold mapped in *.
    assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    pose proof (is6_wrap_h _ _ _ _ Msc) as C16. pose proof (is6_check_h _ _ _ _ Msc) as C32.
    pose proof (cell_lo1_4 _ _ _ C16) as C16b. pose proof (cell_lo2_8 _ _ _ C32) as C32b.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    pose proof (Z.mod_pos_bound (is_check s) (2 ^ 16) ltac:(lia)) as Hckr16.
    assert (Hne' : ir_hold r1 <> is_check s mod 2 ^ 16) by (rewrite <- (Z.land_ones (is_check s) 16) by lia; exact Hne).
    l1sx_armP hcj_pins ilS 30%nat [false; true] [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 35%nat)] (@nil (Z * expr))
      [(45%nat, 8); (46%nat, 2 ^ 16); (47%nat, 2 ^ 32)] v r1 [is_wrap s; is_check s mod 2 ^ 16; is_flags s mod 2 ^ 32] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1a14))) M s6u_rom) R' HR' Hfr Hms.
    5: u1sx_cut_sok.
    9: u1sx_go_sok.
    8: u1sx_go_sok.
    7: u1sx_go_sok.
    6: u1sx_go_sok.
    5: u1sx_go_sok.
    4: l1sx_ob_fb.
    3: u1sx_cut_vb.
    34: u1sx_go_vb.
    33: u1sx_go_vb.
    32: u1sx_go_vb.
    31: u1sx_go_vb.
    30: u1sx_go_vb.
    29: u1sx_go_vb.
    28: u1sx_go_vb.
    27: u1sx_go_vb.
    26: u1sx_go_vb.
    25: u1sx_go_vb.
    24: u1sx_go_vb.
    23: u1sx_go_vb.
    22: u1sx_go_vb.
    21: u1sx_go_vb.
    20: u1sx_go_vb.
    19: u1sx_go_vb.
    18: u1sx_go_vb.
    17: u1sx_go_vb.
    16: u1sx_go_vb.
    15: u1sx_go_vb.
    14: u1sx_go_vb.
    13: u1sx_go_vb.
    12: u1sx_go_vb.
    11: u1sx_go_vb.
    10: u1sx_go_vb.
    9: u1sx_go_vb.
    8: u1sx_go_vb.
    7: u1sx_go_vb.
    6: u1sx_go_vb.
    5: u1sx_go_vb.
    4: u1sx_go_vb.
    3: u1sx_go_vb.
    2: l1sx_ob_pins.
    1: u1sx_cut_sc.
    7: u1sx_go_sc.
    6: u1sx_go_sc.
    5: u1sx_go_sc.
    4: u1sx_go_sc.
    3: u1sx_go_sc.
    2: u1sx_go_sc.
    1: u1sx_go_sc.
    2: try (first [ u1sx_sepfast | arm_side ]).
    1: try (first [ u1sx_sepfast | arm_side ]).
    all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "HBAD LEFT" G end.
    set (M1 := wbytes M (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrU.a_inflate_15)) in *.
    set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209)) in *.
    set (c' := icset_msg c MSG_header_crc_mismatch).
    assert (HM1 : LMEM v (mkW s c' r1) M1) by (exact (LMEM_store_msg v C s c r1 M MSG_header_crc_mismatch HM Hput)).
    assert (HM2 : LMEM v (mkW (iset_mode s BAD) c' r1) M2).
    { apply (LMEM_store_scalar v C s c' r1 _ M1 8 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6_upd_mode_h M1 (cv_S v) _ s BAD (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    pose proof (icset_msg_facts c MSG_header_crc_mismatch) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
    arm_disp C HM2 Hfr R2 Hms2 G26' Hfr2.
    exists R2, M2, (arm6_pc (is_mode (iset_mode s BAD))). split; [eapply msteps_trans; [| exact Hms2]; subst M2 M1; by_run Hms|].
    cbn [arm_post]. split; [reflexivity|]. split; [| split; [apply same_blocks_mode |]].
    + split; [exact HM2|]. split; [subst M2 M1; retc_tower C HRC|]. split.
      * apply (LX_step0 v s c r1 (iset_mode s BAD) c' r1 HX NH NB); try reflexivity;
          first [exact Xret | (subst c'; rewrite E11; unfold MSG_header_crc_mismatch; lia) | live_mode_tac | bk_side].
      * symex_reg HR' (19%bv : reg) as G18'. symex_reg HR' (26%bv : reg) as G25'. symex_reg HR' (23%bv : reg) as G24'.
        unfold LREG_arm, LVARS; cbn [w_r]. split; [lfix_close2 Hfr2 Hfr HR'|]. split; [| intros _; exact G26'].
        regs_via2 Hfr2 Hfr; first [exact G18' | exact G25' | exact G24' | match goal with |- ?G => idtac "HBAD REG LEFT" G end].
    + subst M2 M1.
      apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
  Qed.

  (** FHCRC clear: + 0x19ac straight to the crc32 call, the registers untouched *)
  Lemma hcrc_skip_call : forall s c r R M,
    cv_hd v = 0 -> Z.land (is_flags s mod 2 ^ 32) 512 = 0 ->
    LMEM v (mkW s c r) M -> LFIXa v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x19a0))) M s6u_rom) (mkst R1 (Z_to_bv 64 AddrU.f_crc32) M s6u_rom)
      /\ HCALL r R1.
  Proof.
    intros s c r R M Hhd Hf HM HF HV RI.
    open_ictx C. open_lmem HM. open_fixa HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (is6_flags_h _ _ _ _ Msc) as C24. pose proof (is6_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    l1sx_armP hca_pins ilS 12%nat [true; true] [RVal (EVar 45%nat); RVal (ELit 0)] (@nil (Z * expr)) [(45%nat, 2 ^ 32)] v r [is_flags s mod 2 ^ 32] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x19a0))) M s6u_rom) R1 HR1 Hfr Hms.
    5: l1sx_ob_sok.
    4: l1sx_ob_fb.
    3: u1sx_cut_vb.
    30: u1sx_go_vb.
    29: u1sx_go_vb.
    28: u1sx_go_vb.
    27: u1sx_go_vb.
    26: u1sx_go_vb.
    25: u1sx_go_vb.
    24: u1sx_go_vb.
    23: u1sx_go_vb.
    22: u1sx_go_vb.
    21: u1sx_go_vb.
    20: u1sx_go_vb.
    19: u1sx_go_vb.
    18: u1sx_go_vb.
    17: u1sx_go_vb.
    16: u1sx_go_vb.
    15: u1sx_go_vb.
    14: u1sx_go_vb.
    13: u1sx_go_vb.
    12: u1sx_go_vb.
    11: u1sx_go_vb.
    10: u1sx_go_vb.
    9: u1sx_go_vb.
    8: u1sx_go_vb.
    7: u1sx_go_vb.
    6: u1sx_go_vb.
    5: u1sx_go_vb.
    4: u1sx_go_vb.
    3: u1sx_go_vb.
    2: l1sx_ob_pins.
    1: l1sx_ob_sc.
    all: try arm_side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "HSK LEFT" G end.
    exists R1. split; [by_run Hms|].
    symex_reg HR1 (1%bv : reg) as A1. symex_reg HR1 (11%bv : reg) as A11.
    unfold HCALL. repeat match goal with |- _ /\ _ => split end;
      first [ exact A1 | rewrite A11; reflexivity | rewrite A1; reflexivity
            | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
            | match goal with |- ?G => idtac "HSK HCALL LEFT" G end ].
  Qed.
End HcrcBody.
End FXG.
