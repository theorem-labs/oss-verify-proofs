(*         (P2-C,           ): the P twin of                   (      , E12). The NAME arm on the dsl plain image
   (inflate + 0x1184), COMMENT's twin (InflGzCom3p). FNAME clear: head NULL, length := 0, mode := COMMENT and COMMENT's
   code at + 0x126c (nm_skip); FNAME set and no input: leave (nm_dry); else the byte loop (InflGzName1p), the header crc
   over the bytes taken (nmx_crc), then leave or COMMENT (InflGzName2p). COMMENT's code is entered by falling through
   + 0x126c with the whole LFIX (s3 reloaded), so the COMMENT part is InflGzCom3p.arm_COMMENT_core. Made from
   InflGzCom3p by                           *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun InflateInvC ZChkAdl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflNeed6p InflDisp6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import Callee6cp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6P Require Import InflGzChk0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzHcrc1p InflGzHcrc2p InflGzHcrc3p InflGzCom1p InflGzCom2p InflGzComMp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzCom3p InflGzName1p InflGzName2p InflGzNameMp.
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

Section NameArm.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_fixc HF :=
    let X := fresh in pose proof HF as X; unfold LFIXc, INF_FRAME in X;
    destruct X as (G2 & G25 & G10 & G11 & G21 & G31 & G29 & G24 & G3 & G4).

  Ltac reg_close HR1 Hfr :=
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G;
              first [ reflexivity | apply zw_neg_mod | f_equal; lia
                    | change 18446744073709535436 with ((-16180) mod 2 ^ 64); rewrite zw_neg_mod; reflexivity
                    | match goal with |- ?GG => idtac "CM REG" GG end ] end
          | match goal with |- ?GG => idtac "CM CLOSE LEFT" GG end ].

  (** FNAME clear: + 0x1184 .. + 0x119c .. `j + 0x125c` .. + 0x126c (length := 0, mode := COMMENT; head is NULL) *)
  Lemma nm_skip : forall s c r R M,
    Z.land (is_flags s) 2048 = 0 -> cv_hd v = 0 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x117c))) M s6p_rom)
        (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1264))) (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16187)) s6p_rom)
      /\ LFIX v R1 /\ LVARS v (mkW s c r) R1.
  Proof using C.
    intros s c r R M Hf Hhd HM HF HV RI.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (is6p_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    pose proof (cm_flags_b1 v s M (is6p_flags_h _ _ _ _ Msc)) as C25.
    assert (Hfbr : 0 <= (is_flags s / 256) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
    assert (Hfb : Z.land ((is_flags s / 256) mod 256) 8 = 0) by (apply (proj2 (flagb1_bit (is_flags s) 3 ltac:(lia))); exact Hf).
    remember ((is_flags s / 256) mod 256) as fb eqn:Efb.
    arm_symex_open ilS 12%nat [false; true] [RVal (EVar 45%nat); RVal (ELit 0)] (@nil (Z * expr)) [(45%nat, 256)] v r [fb] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x117c))) M s6p_rom) R1 HR1 Hfr Hms.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "NMS LEFT" G end.
    exists R1. split; [by_run Hms|].
    unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.

  (** FNAME set and no input: + 0x1184 .. + 0x11a4 `beqz s1` .. the leave *)
  Lemma nm_dry : forall s c r R M,
    Z.land (is_flags s) 2048 <> 0 -> ir_have r = 0 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x117c))) M s6p_rom) (mkst R1 (Z_to_bv 64 pc6p_leave) M s6p_rom)
      /\ LREG_leave v (mkW s c r) R1.
  Proof using C.
    intros s c r R M Hf Hh HM HRC HF HV RI.
    open_ictx C. open_lmem HM. open_frame Mfr. open_retc HRC. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (cm_flags_b1 v s M (is6p_flags_h _ _ _ _ Msc)) as C25.
    assert (Hfbr : 0 <= (is_flags s / 256) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
    assert (Hfb : Z.land ((is_flags s / 256) mod 256) 8 <> 0) by (intros E; apply Hf; apply (proj1 (flagb1_bit (is_flags s) 3 ltac:(lia))); exact E).
    remember ((is_flags s / 256) mod 256) as fb eqn:Efb.
    arm_symex_open ilS 12%nat [true; true] [RVal (EVar 45%nat); RVal (EVar 46%nat)] (@nil (Z * expr)) [(45%nat, 256); (46%nat, 2 ^ 64)] v r
      [fb; ir_ret r mod 2 ^ 64] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x117c))) M s6p_rom) R1 HR1 Hfr Hms.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "NMD LEFT" G end.
    exists R1. split; [by_run Hms|].
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.

  (** the header crc over the name bytes taken: + 0x1208 .. crc32(check, next, copy) (s10 := ra across it) .. + 0x1234
      (t4 / t6 / ra / a1 / a0 reloaded, check := the result) .. + 0x1250 *)
  Lemma nmx_crc : forall s c r copy len R M,
    hcrc_on s = true -> 0 < copy <= ir_have r -> 0 <= len < 256 -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    CMLx v r copy R -> getr R 20 = zw len ->
    exists R1 M1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1200))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1248))) M1 s6p_rom)
      /\ CMX v r copy len R1 /\ LMEM v (mkW (cm_s1 s c r copy) c r) M1 /\ RETC v (mkW (cm_s1 s c r copy) c r) M1
      /\ MFRAME v (ir_put r) (ir_put r) M M1 /\ 0 <= is_check (cm_s1 s c r copy) < 2 ^ 64.
  Proof using C CRC ROMok.
    intros s c r copy len R M Hon Hc Hl Hwr Hck HM HRC RI CI HL H19. pose proof Hon as Hon0.
    destruct HL as (HF & G9 & G18 & G1 & G22 & G23 & G26 & G12 & G8 & G27). open_fixc HF.
    open_ictx C. open_lmem HM. open_retc HRC. open_rinv RI. open_cinv CI. open_frame Mfr. unfold mapped in *.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (is6p_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b. pose proof (is6p_check_h _ _ _ _ Msc) as C32.
    pose proof (cm_flags_b1 v s M (is6p_flags_h _ _ _ _ Msc)) as C25.
    assert (Hfbr : 0 <= (is_flags s / 256) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
    unfold hcrc_on in Hon. apply andb_prop in Hon. destruct Hon as [F1 W1].
    apply Bool.negb_true_iff, Z.eqb_neq in F1. apply Bool.negb_true_iff, Z.eqb_neq in W1.
    assert (Hfb : Z.land ((is_flags s / 256) mod 256) 2 <> 0) by (intros E; apply F1; apply (proj1 (flagb1_bit (is_flags s) 1 ltac:(lia))); exact E).
    remember ((is_flags s / 256) mod 256) as fb eqn:Efb.
    arm_symexP_open (cmx_pins ++ [(27, EAdd (EVar 43%nat) (EVar 44%nat))]) (ilSx [AddrP.f_crc32] []) 16%nat [false; false]
      [RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31); (47%nat, 256); (48%nat, 256); (49%nat, 8); (50%nat, 2 ^ 64)] v r
      [ir_next r + copy; copy; len; fb; is_wrap s; is_check s] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1200))) M s6p_rom) R1 HR1 Hfr1 Hms1.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _ _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "NMC1 LEFT" G end.
    symex_reg HR1 (10%bv : reg) as A10. symex_reg HR1 (11%bv : reg) as A11. symex_reg HR1 (12%bv : reg) as A12. symex_reg HR1 (1%bv : reg) as A1.
    symex_reg HR1 (27%bv : reg) as A26.
    assert (A2 : getr R1 2 = zw (cv_sp v - 224)) by (rewrite (Hfr1 (2%bv : reg) eq_refl); exact G2).
    set (n := Z.to_nat copy).
    assert (Hn : Z.of_nat n = copy) by (subst n; apply Z2Nat.id; lia).
    set (d := cbytes (arr_get (ic_input c)) (ir_next r) n).
    assert (Hlen : length d = n) by (subst d; apply cbytes_length).
    pose proof (cells_rdn_bytes DPImg.psegs M (cv_I0 v) (cv_NI v) (arr_get (ic_input c)) (ir_next r) n Minp
                  ltac:(clear - Rnx0; lia) ltac:(rewrite Hn; clear - Hc Rnx0 Rhv0 Rnh; lia) ltac:(clear - CI0; lia) ltac:(clear - CI0; lia)) as Hrdn.
    fold d in Hrdn. rewrite <- Hlen in Hrdn.
    destruct (CRC M R1 (is_check s) (cv_I0 v + ir_next r) d (cv_sp v - 224) (zw (addr! (AddrP.f_inflate + 0x122c))) Hrdn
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
    assert (P9 : getr R2 18 = zw (ir_have r)) by (rewrite (Hfr2 (18%bv : reg) eq_refl), (Hfr1 (18%bv : reg) eq_refl); exact G9).
    assert (P18 : getr R2 19 = zw (cv_P0 v + ir_put r)) by (rewrite (Hfr2 (19%bv : reg) eq_refl), (Hfr1 (19%bv : reg) eq_refl); exact G18).
    assert (P22 : getr R2 23 = zw (ir_hold r)) by (rewrite (Hfr2 (23%bv : reg) eq_refl), (Hfr1 (23%bv : reg) eq_refl); exact G22).
    assert (P23 : getr R2 24 = zw (ir_bits r)) by (rewrite (Hfr2 (24%bv : reg) eq_refl), (Hfr1 (24%bv : reg) eq_refl); exact G23).
    assert (P8 : getr R2 9 = zw (cv_I0 v + (ir_next r + copy))) by (rewrite (Hfr2 (9%bv : reg) eq_refl), (Hfr1 (9%bv : reg) eq_refl); exact G8).
    assert (P27 : getr R2 26 = zw copy) by (rewrite (Hfr2 (26%bv : reg) eq_refl), (Hfr1 (26%bv : reg) eq_refl); exact G27).
    assert (P19 : getr R2 20 = zw len) by (rewrite (Hfr2 (20%bv : reg) eq_refl), (Hfr1 (20%bv : reg) eq_refl); exact H19).
    assert (P26 : getr R2 27 = zw (ir_left r)) by (rewrite (Hfr2 (27%bv : reg) eq_refl); exact A26).
    assert (P3 : getr R2 3 = getr (cv_R0 v) 3) by (rewrite (Hfr2 (3%bv : reg) eq_refl), (Hfr1 (3%bv : reg) eq_refl); exact G3).
    assert (P4 : getr R2 4 = getr (cv_R0 v) 4) by (rewrite (Hfr2 (4%bv : reg) eq_refl), (Hfr1 (4%bv : reg) eq_refl); exact G4).
    clear Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W.
    clear Fsv F104 F96 F88 F72 F56 F48 F40 F32 F24 F16 F8 Fd0 C16 C16b C32 C25 Mret.
    pose proof HM3 as HM3'. open_lmem HM3'. open_frame Mfr. unfold mapped in *.
    (* + 0x1234 .. + 0x1250: t4 := 30, t6 := 88(sp), ra := s10 (left), a1 := flush, a0 := ZP, check := the result *)
    arm_symexP_open [(2, EVar 32%nat); (8, EVar 33%nat); (10, EVar 48%nat); (22, EAdd (EVar 33%nat) (ELit 168)); (25, ELit AddrP.a_inflate_1);
                (18, EVar 36%nat); (19, EAdd (EVar 37%nat) (EVar 38%nat)); (23, EVar 40%nat); (24, EVar 41%nat); (27, EVar 39%nat);
                (9, EAdd (EVar 43%nat) (EVar 45%nat)); (26, EVar 46%nat); (20, EVar 47%nat)]
      (ilSx [(addr! (AddrP.f_inflate + 0x1248))] []) 10%nat (@nil bool) [RVal (ELit 18446744073709535436); RVal (EVar 35%nat); RVal (EVar 34%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31); (47%nat, 256); (48%nat, 2 ^ 32)] v r
      [ir_next r + copy; copy; len; A] NoVals (famA c s)
      (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x122c))) mem3 s6p_rom) R3 HR3 Hfr3 Hms3.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _ _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "NMC2 LEFT" G end.
    set (M4 := wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) in *.
    assert (Es1 : cm_s1 s c r copy = iset_check s A) by (unfold cm_s1; rewrite Hon0; reflexivity).
    rewrite Es1.
    assert (HM4 : LMEM v (mkW (iset_check s A) c r) M4).
    { apply (LMEM_store_scalar v C s c r _ mem3 40 _ HM3); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_check_h mem3 (cv_S v) _ s A (lm_sc _ _ _ HM3)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    exists R3, M4. split.
    { apply (msteps_trans _ _ (mkst R1 (Z_to_bv 64 AddrP.f_crc32) M s6p_rom)); [by_run Hms1|].
      apply (msteps_trans _ _ (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x122c))) mem3 s6p_rom)); [by_run Hms2|].
      subst M4. by_run Hms3. }
    split.
    { unfold CMX, LFIXc, INF_FRAME. reg_close HR3 Hfr3. }
    split; [exact HM4|]. split; [subst M4; retc_tower C HRC3|].
    split; [subst M4; apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [exact HF3 | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]|].
    change (is_check (iset_check s A)) with A. lia.
  Qed.
End NameArm.

Section ArmNAME.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.
  Hypothesis CRCN : crc32_null_run6pj ROM.

  (** NAME's code from its entry *)
  Lemma arm_NAME_core : forall v s c r R M, ictx v ->
    is_mode s = NAME -> cv_hd v = 0 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x117c))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M (arm_NAME (mkW s c r)) R' M' pc'.
  Proof using CRC CRCN ROMok.
    intros v s c r R M C Hmode Hhd Hck HM HRC HX HF HV RI CI.
    pose proof HX as HX0. open_lx HX0.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Xwrap_rng; lia).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    open_ictx C. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    destruct (Z.eq_dec (Z.land (is_flags s) 2048) 0) as [F0 | F1].
    - (* FNAME clear *)
      rewrite (arm_NAME_skip_run s c r F0).
      destruct (nm_skip v C s c r R M F0 Hhd HM HF HV RI) as (R1 & Hms1 & HF1 & HV1).
      set (Ma := wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) in *.
      set (M1 := wbytes Ma (zw (cv_S v + 8)) (Z_to_le_bytes 4 16187)) in *.
      assert (HMa : LMEM v (mkW (iset_length s 0) c r) Ma).
      { apply (LMEM_store_scalar v C s c r _ M 108 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6p_upd_length_h M (cv_S v) _ s 0 (lm_sc _ _ _ HM)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HM1 : LMEM v (mkW (iset_mode (iset_length s 0) COMMENT) c r) M1).
      { apply (LMEM_store_scalar v C _ c r _ Ma 8 _ HMa); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6p_upd_mode_h Ma (cv_S v) _ _ COMMENT (lm_sc _ _ _ HMa)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HRC1 : RETC v (mkW (iset_mode (iset_length s 0) COMMENT) c r) M1) by (subst M1 Ma; retc_tower C HRC).
      assert (HX1 : LX v (mkW (iset_mode (iset_length s 0) COMMENT) c r)).
      { apply (LX_step0 v s c r _ c r HX NH NB); try reflexivity; first [exact Xret | exact Xmsg | live_mode_tac | bk_side]. }
      destruct (arm_COMMENT_core ROM ROMok CRC CRCN v (iset_mode (iset_length s 0) COMMENT) c r R1 M1 C eq_refl Hhd Hck HM1 HRC1 HX1 HF1 HV1 RI CI)
        as (R' & M' & pc' & Hms2 & HP2).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      apply (arm_post_chain v (mkW s c r) (mkW (iset_mode (iset_length s 0) COMMENT) c r) M M1); [| | exact HP2].
      { unfold same_blocks; cbn [w_s]. split; [reflexivity | split; reflexivity]. }
      cbn [w_r]. subst M1 Ma.
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
    - destruct (Z.eq_dec (ir_have r) 0) as [H0 | H1].
      + (* FNAME set, no input *)
        rewrite (arm_NAME_dry_run s c r F1 H0).
        destruct (nm_dry v C s c r R M F1 H0 HM HRC HF HV RI) as (R1 & Hms1 & HL1).
        exists R1, M, pc6p_leave. split; [exact Hms1|].
        cbn [arm_post w_r]. split; [reflexivity|]. split; [| apply MFRAME_refl].
        split; [exact HM|]. split; [exact HX|]. split; [apply same_blocks_refl | exact HL1].
      + (* the scan *)
        destruct (scan_zero (ic_input c) (ir_next r) (ir_have r)) as [copy len] eqn:Esz.
        rewrite (arm_NAME_scan_run s c r copy len F1 H1 Esz).
        destruct (nm_entry v C s c r R M F1 ltac:(lia) HM HF HV RI CI) as (R1 & Hms1 & HL1).
        destruct (nml_loop v C (Z.to_nat (ir_have r)) s c r 0 R1 M 0 HM Hhd RI CI ltac:(lia) ltac:(lia) HL1)
          as (R2 & Hms2 & HL2 & H19 & Hcp & Hln).
        rewrite Z.sub_0_r, <- scan_zero_sz, Esz in HL2, H19, Hcp, Hln. cbn [fst snd] in HL2, H19, Hcp, Hln.
        assert (Hc : 0 < copy <= ir_have r) by (clear - Hcp; lia).
        set (s1 := cm_s1 s c r copy). set (r1 := cm_r1 r copy).
        assert (Es1w : is_wrap s1 = is_wrap s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1b : is_wbits s1 = is_wbits s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1f : is_flags s1 = is_flags s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1m : is_mode s1 = is_mode s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1h : is_havedict s1 = is_havedict s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1k : is_back s1 = is_back s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1d : is_head s1 = is_head s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (SB1 : same_blocks s s1) by (subst s1; unfold cm_s1, same_blocks; destruct (hcrc_on s); (split; [reflexivity | split; reflexivity])).
        assert (E1n : ir_next r1 = ir_next r + copy) by reflexivity.
        assert (E1h : ir_have r1 = wrap32 (ir_have r - copy)) by reflexivity.
        rewrite wrap32_id in E1h by (clear - Hc Rhv0 Rnh Rnx0 CI0; lia).
        assert (RI1 : RINV (cv_NI v) (cv_NO v) r1).
        { unfold RINV. rewrite E1n, E1h. change (ir_put r1) with (ir_put r). change (ir_left r1) with (ir_left r).
          change (ir_in r1) with (ir_in r). change (ir_out r1) with (ir_out r). change (ir_bits r1) with (ir_bits r).
          change (ir_hold r1) with (ir_hold r). clear - Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Rhold Hc.
          repeat split; first [assumption | lia]. }
        assert (PRE : exists R3 M3,
                   msteps DPImg.psegs (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1200))) M s6p_rom) (mkst R3 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1248))) M3 s6p_rom)
                   /\ CMX v r copy len R3 /\ LMEM v (mkW s1 c r) M3 /\ RETC v (mkW s1 c r) M3
                   /\ MFRAME v (ir_put r) (ir_put r) M M3 /\ 0 <= is_check s1 < 2 ^ 64).
        { destruct (hcrc_on s) eqn:Hon.
          - exact (nmx_crc v C ROM ROMok CRC s c r copy len R2 M Hon Hc Hln Hwr Hck HM HRC RI CI HL2 H19).
          - destruct (nmx_nocrc v C s c r copy len R2 M Hon Hc Hln HM RI Hwr HL2 H19) as (R3 & Hms3 & HX3).
            assert (Es : s1 = s) by (subst s1; unfold cm_s1; rewrite Hon; reflexivity). rewrite Es.
            exists R3, M. split; [exact Hms3|]. split; [exact HX3|]. split; [exact HM|]. split; [exact HRC|].
            split; [apply MFRAME_refl | exact Hck]. }
        destruct PRE as (R3 & M3 & Hms3 & HX3 & HM3 & HRC3 & HF3 & Hck3).
        assert (HM3r : LMEM v (mkW s1 c r1) M3) by (apply (LMEM_regs v s1 c r c r1 M3 HM3); reflexivity).
        assert (HX1 : LX v (mkW s1 c r1)).
        { apply (LX_step0 v s c r s1 c r1 HX NH NB);
            first [ exact Es1w | exact Es1b | exact Es1f | rewrite Es1m; exact Xlive | reflexivity | exact Xret | exact Xmsg
                  | exact Es1h | rewrite Es1m, Es1k; exact Xbk | (rewrite Es1m; reflexivity) ]. }
        destruct (Z.eq_dec len 0) as [L0 | L1].
        * (* the name ends here: length := 0, COMMENT *)
          subst len. cbn [Z.eqb negb].
          destruct (nmx_ok v C s1 c r copy R3 M3 Hc HM3 RI HX3) as (R4 & Hms4 & HF4 & HV4).
          set (Ma := wbytes M3 (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) in *.
          set (M4 := wbytes Ma (zw (cv_S v + 8)) (Z_to_le_bytes 4 16187)) in *.
          assert (HMa : LMEM v (mkW (iset_length s1 0) c r1) Ma).
          { apply (LMEM_store_scalar v C s1 c r1 _ M3 108 _ HM3r); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
            apply (is6p_upd_length_h M3 (cv_S v) _ s1 0 (lm_sc _ _ _ HM3r)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
          assert (HM4 : LMEM v (mkW (iset_mode (iset_length s1 0) COMMENT) c r1) M4).
          { apply (LMEM_store_scalar v C _ c r1 _ Ma 8 _ HMa); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
            apply (is6p_upd_mode_h Ma (cv_S v) _ _ COMMENT (lm_sc _ _ _ HMa)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
          assert (HRC4 : RETC v (mkW (iset_mode (iset_length s1 0) COMMENT) c r1) M4) by (subst M4 Ma; retc_tower C HRC3).
          assert (HX4 : LX v (mkW (iset_mode (iset_length s1 0) COMMENT) c r1)).
          { apply (LX_step0 v s1 c r1 _ c r1 HX1 ltac:(rewrite Es1m; exact NH) ltac:(rewrite Es1m; exact NB)); try reflexivity;
              first [exact Xret | exact Xmsg | live_mode_tac | bk_side]. }
          destruct (arm_COMMENT_core ROM ROMok CRC CRCN v (iset_mode (iset_length s1 0) COMMENT) c r1 R4 M4 C eq_refl
                      Hhd Hck3 HM4 HRC4 HX4 HF4 HV4 RI1 CI) as (R' & M' & pc' & Hms5 & HP5).
          exists R', M', pc'. split.
          { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3|].
            eapply msteps_trans; [exact Hms4 | exact Hms5]. }
          apply (arm_post_chain v (mkW s c r) (mkW (iset_mode (iset_length s1 0) COMMENT) c r1) M M4); [| | exact HP5].
          { cbn [w_s]. unfold same_blocks in *. change (is_self_blk (iset_mode (iset_length s1 0) COMMENT)) with (is_self_blk s1).
            change (is_window_blk (iset_mode (iset_length s1 0) COMMENT)) with (is_window_blk s1).
            change (is_wbits (iset_mode (iset_length s1 0) COMMENT)) with (is_wbits s1). exact SB1. }
          cbn [w_r]. subst M4 Ma. change (ir_put r1) with (ir_put r).
          apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
          apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [exact HF3 | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        * (* the name goes on: leave *)
          rewrite (proj2 (Z.eqb_neq _ _) L1). cbn [negb].
          destruct (nmx_leave v C s1 c r copy len R3 M3 Hc ltac:(clear - Hln L1; lia) HM3 HRC3 RI HX3) as (R4 & Hms4 & HL4).
          exists R4, M3, pc6p_leave. split.
          { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3 | exact Hms4]. }
          cbn [arm_post w_r]. split; [reflexivity|]. split; [| exact HF3].
          split; [exact HM3r|]. split; [exact HX1|]. split; [exact SB1 | exact HL4].
  Qed.

  Theorem arm_NAME_sim : arm_stmt0 NAME.
  Proof using CRC CRCN ROMok.
    intros v w R M HD0 C Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_16 (cv_flush v) NAME) with arm_NAME.
    change (arm6p_pc NAME) with (addr! (AddrP.f_inflate + 0x117c)).
    destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    open_pinv HP.
    exact (arm_NAME_core v s c r R M C Hmode HD0 (hc_sr_check s SR) HM HRC HX HF HV RI CI).
  Qed.
End ArmNAME.
End FXG.
