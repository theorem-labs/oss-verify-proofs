(*         (P2-C,           ): the P twin of                  (      , E12). EXLEN's header-crc tail on the dsl plain image
   (inflate + 0xef8 .. + 0xf28 .. crc32 .. + 0xf48 .. + 0xf6c .. + 0xf74): length := hold, hold's two low bytes at
   sp + 116 / 117 (the frame hole, InflGzLibp), s0 := ra (left), crc32(check, sp + 116, 2), t4 / t6 / ra / a1 / a0
   reloaded, INITBITS, check := the result, mode := EXTRA. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import Callee6cp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6P Require Import InflGzChk0p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzLibp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzCom1p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExt1p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExl1p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExlMp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExl3p.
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

Section ExlCrc.
  Variable v : icv.
  Hypothesis C : ictx v.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.

  Ltac open_elje HJ :=
    let X := fresh in pose proof HJ as X; unfold ELJE, LVR in X;
    destruct X as (HF & (G9 & G18 & G1 & G22 & G23) & G12 & G26); open_fix HF.

  (** + 0xef8 .. the crc32 call: length := hold, hold's two bytes at sp + 116 / 117, s0 := left *)
  Definition ECALL (r : iregs) (s : inflate_state) (R : bvmap 5 word) : Prop :=
    getr R 1 = zw (addr! (AddrP.f_inflate + 0xf40)) /\ getr R 2 = zw (cv_sp v - 224) /\ getr R 10 = zw (is_check s)
    /\ getr R 11 = zw (cv_sp v - 224 + 116) /\ getr R 12 = zw 2
    /\ getr R 8 = zw (cv_S v) /\ getr R 9 = zw (ir_left r) /\ getr R 3 = getr (cv_R0 v) 3 /\ getr R 4 = getr (cv_R0 v) 4
    /\ getr R 22 = zw (cv_S v + 168) /\ getr R 25 = zw A6P_JTAB /\ getr R 20 = zw 16209
    /\ getr R 18 = zw (ir_have r) /\ getr R 19 = zw (cv_P0 v + ir_put r) /\ getr R 23 = zw (ir_hold r) /\ getr R 24 = zw (ir_bits r)
    /\ getr R 27 = zw (cv_I0 v + ir_next r).

  Lemma exl_tc_call : forall s c r R M,
    hcrc_on s = true -> cv_hd v = 0 -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> ELJE v (is_flags s mod 2 ^ 32) c r R ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xef0))) M s6p_rom)
        (mkst R1 (Z_to_bv 64 AddrP.f_crc32)
           (wbytes (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (ir_hold r)))
              (zw (cv_sp v - 224 + 116)) (Z_to_le_bytes 1 (ir_hold r))) (zw (cv_sp v - 224 + 117)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 8))) s6p_rom)
      /\ ECALL r s R1.
  Proof using C.
    intros s c r R M Hon Hhd Hwr Hck HM RI HJ. open_elje HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    pose proof (is6p_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    pose proof (is6p_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b. pose proof (is6p_check_h _ _ _ _ Msc) as C32.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    unfold hcrc_on in Hon. apply andb_prop in Hon. destruct Hon as [F1 W1].
    apply Bool.negb_true_iff, Z.eqb_neq in F1. apply Bool.negb_true_iff, Z.eqb_neq in W1.
    assert (F1' : Z.land (is_flags s mod 2 ^ 32) 512 <> 0) by (rewrite land_mod32_m by lia; exact F1).
    arm_symexP_open elje_pins (ilSx [AddrP.f_crc32] []) 26%nat [true; false; true] [RVal (ELit 0); RVal (EVar 46%nat); RVal (EVar 47%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 32); (46%nat, 8); (47%nat, 2 ^ 64)] v r [is_flags s mod 2 ^ 32; is_wrap s; is_check s] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xef0))) M s6p_rom) R1 HR1 Hfr1 Hms1.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "ETC LEFT" G end.
    exists R1. split; [by_run Hms1|].
    unfold ECALL. repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR1 n as G; rewrite G; first [reflexivity | f_equal; lia] end
            | match goal with |- ?GG => idtac "ETC CLOSE LEFT" GG end ].
  Qed.
  (** the memory at the crc32 call *)
  Definition exl_mb (M : word -> option byte) (h : Z) : word -> option byte :=
    wbytes (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 h)) (zw (cv_sp v - 224 + 116)) (Z_to_le_bytes 1 h))
      (zw (cv_sp v - 224 + 117)) (Z_to_le_bytes 1 (h / 2 ^ 8)).
  Definition exl_crc2 (s : inflate_state) (h : Z) : Z := icrc32_upd (is_check s) [wrap8 h; wrap8 (Z.shiftr h 8)].

  (** the crc32 call, to its return at + 0xf48 *)
  Lemma exl_tc_crc : forall s c r R1 M,
    0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> ECALL r s R1 ->
    exists R2 mem3,
      msteps DPImg.psegs (mkst R1 (Z_to_bv 64 AddrP.f_crc32) (exl_mb M (ir_hold r)) s6p_rom)
        (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf40))) mem3 s6p_rom)
      /\ getr R2 10 = zw (exl_crc2 s (ir_hold r)) /\ getr R2 2 = zw (cv_sp v - 224)
      /\ getr R2 8 = zw (cv_S v) /\ getr R2 9 = zw (ir_left r) /\ getr R2 3 = getr (cv_R0 v) 3 /\ getr R2 4 = getr (cv_R0 v) 4
      /\ getr R2 22 = zw (cv_S v + 168) /\ getr R2 25 = zw A6P_JTAB /\ getr R2 20 = zw 16209
      /\ getr R2 18 = zw (ir_have r) /\ getr R2 19 = zw (cv_P0 v + ir_put r) /\ getr R2 23 = zw (ir_hold r) /\ getr R2 24 = zw (ir_bits r)
      /\ getr R2 27 = zw (cv_I0 v + ir_next r)
      /\ LMEM v (mkW (iset_length s (wrap32 (ir_hold r))) c r) mem3 /\ RETC v (mkW (iset_length s (wrap32 (ir_hold r))) c r) mem3
      /\ MFRAME v (ir_put r) (ir_put r) M mem3 /\ 0 <= exl_crc2 s (ir_hold r) < 2 ^ 32.
  Proof using C CRC ROMok.
    intros s c r R1 M Hck HM HRC RI HC.
    destruct HC as (A1 & A2 & A10 & A11 & A12 & Q25 & Q8 & Q3 & Q4 & Q21 & Q24 & Q19 & Q9 & Q18 & Q22 & Q23 & Q26).
    open_ictx C. pose proof HM as HM0. open_lmem HM0. open_rinv RI. unfold mapped in *.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    set (Ma := wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (ir_hold r))).
    set (Mb := exl_mb M (ir_hold r)).
    set (L := wrap32 (ir_hold r)).
    assert (HMa : LMEM v (mkW (iset_length s L) c r) Ma)
      by abstract (unfold Ma; rewrite exl_le4_wrap32;
        apply (LMEM_store_scalar v C s c r _ M 108 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity];
        apply (is6p_upd_length_h M (cv_S v) _ s L (lm_sc _ _ _ HM)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]).
    assert (HRCa : RETC v (mkW (iset_length s L) c r) Ma) by abstract (unfold Ma; retc_tower C HRC).
    assert (AGb : agree_out (HOLE v) Ma Mb)
      by abstract (unfold Mb, exl_mb; fold Ma; apply (hole_wbytes v C); [apply (hole_wbytes v C); [apply agree_out_refl | lia | cbn; lia] | lia | cbn; lia]).
    assert (Gb : forall x, Ma x <> None -> Mb x <> None) by abstract (intros x Hx; unfold Mb, exl_mb; fold Ma; apply wbytes_grows; apply wbytes_grows; exact Hx).
    pose proof (LMEM_agree_hole v C _ c r Ma Mb HMa Hput AGb Gb) as HMb.
    pose proof (RETC_agree_hole v C (mkW (iset_length s L) c r) Ma Mb HRCa AGb) as HRCb.
    pose proof (lm_rod _ _ _ HMb) as Mrodb. pose proof (lm_map_f _ _ _ HMb) as Mmapb. unfold mapped, INF_FRAME, INF_SCRATCH in Mmapb.
    assert (D0 : cell DPImg.psegs Mb (cv_sp v - 224 + 116) 1 (ir_hold r))
      by abstract (unfold Mb, exl_mb; apply cell_write_other; [apply cell_write_same; lia | lia | lia | lia | cbn; lia | cbn; lia]).
    assert (D1 : cell DPImg.psegs Mb (cv_sp v - 224 + 116 + 1) 1 (ir_hold r / 2 ^ 8))
      by abstract (replace (cv_sp v - 224 + 116 + 1) with (cv_sp v - 224 + 117) by lia; unfold Mb, exl_mb; apply cell_write_same; lia).
    pose proof (rdn2_cells Mb (cv_sp v - 224 + 116) (ir_hold r) (ir_hold r / 2 ^ 8) ltac:(lia) ltac:(lia) D0 D1) as Hrdn.
    remember (Z_to_le_bytes 1 (ir_hold r) ++ Z_to_le_bytes 1 (ir_hold r / 2 ^ 8)) as d eqn:Ed in Hrdn.
    assert (Hlen : length d = 2%nat) by abstract (rewrite Ed; reflexivity).
    rewrite <- Hlen in Hrdn.
    destruct (CRC Mb R1 (is_check s) (cv_sp v - 224 + 116) d (cv_sp v - 224) (zw (addr! (AddrP.f_inflate + 0xf40))) Hrdn
                ltac:(clear - Hck; lia) ltac:(clear - Csp; lia) ltac:(rewrite Hlen; clear - Csp; cbn; lia) ltac:(rewrite Hlen; cbn; lia)
                ltac:(unfold CRC_FR6pJ; clear - Csp; lia) ltac:(clear - Csp; lia))
      as (R2 & mem3 & Hms2 & B10 & B2 & Hfr2 & AG & Hgrow).
    { abstract (intros x Hx; apply Mmapb; unfold CRC_FR6pJ in Hx; clear - Hx; lia). }
    { abstract (intros _; right; lia). }
    { abstract (apply ROMok; exact Mrodb). }
    { abstract (apply ret_ok_lit; [lia | reflexivity]). }
    { abstract (exact A1). }
    { abstract (exact A2). }
    { abstract (exact A10). }
    { abstract (change (reg_get R1 11) with (getr R1 11); rewrite A11; reflexivity). }
    { abstract (change (reg_get R1 12) with (getr R1 12); rewrite A12, Hlen; reflexivity). }
    assert (Hbm : Forall (fun b => 0 <= b < 256) (map bv_unsigned d))
      by abstract (apply Forall_forall; intros b Hb; apply in_map_iff in Hb; destruct Hb as (y & <- & _);
        pose proof (bv_unsigned_in_range _ y) as Ry; unfold bv_modulus in Ry; change (2 ^ Z.of_N 8) with 256 in Ry; exact Ry).
    assert (EC0 : CkModel.crc32_z_model (cv_sp v - 224 + 116) (is_check s) (map bv_unsigned d) = icrc32_upd (is_check s) (map bv_unsigned d))
      by abstract (rewrite CkZAgree.crc32_z_agree by exact Hbm; reflexivity).
    assert (EC : CkModel.crc32_z_model (cv_sp v - 224 + 116) (is_check s) (map bv_unsigned d) = exl_crc2 s (ir_hold r))
      by abstract (rewrite EC0; unfold exl_crc2; f_equal; rewrite Ed, bytes2_val, !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflArmLib6p.wrap8_mod, Z.shiftr_div_pow2 by lia; reflexivity).
    assert (HA32 : 0 <= exl_crc2 s (ir_hold r) < 2 ^ 32) by abstract (rewrite <- EC, EC0; apply icrc32_upd_range32; exact Hbm).
    rewrite EC in B10. change (reg_get R2 10) with (getr R2 10) in B10. change (reg_get R2 2) with (getr R2 2) in B2.
    assert (AG' : agree_out (SCR v) Mb mem3)
      by abstract (eapply agree_out_weaken; [exact AG|]; intros x Hx; unfold SCR, INF_FRAME, INF_SCRATCH, CRC_FR6pJ in *; cbn in Hx |- *; clear - Hx; lia).
    assert (HFa : MFRAME v (ir_put r) (ir_put r) M Ma)
      by abstract (unfold Ma; apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]).
    pose proof (MFRAME_of_hole v C (ir_put r) Ma Mb AGb Gb) as HFb.
    assert (HFc : MFRAME v (ir_put r) (ir_put r) Mb mem3)
      by abstract (split; [lia|]; split; [exact Hgrow|];
        intros x N1 N2 N3 N4; rewrite (AG x) by (unfold in_franges, CRC_FR6pJ, INF_FRAME, INF_SCRATCH in *; cbn; clear - N1; lia); reflexivity).
    exists R2, mem3. split; [exact Hms2|]. split; [exact B10|]. split; [exact B2|].
    split; [rewrite (Hfr2 (8%bv : reg) eq_refl); exact Q25|]. split; [rewrite (Hfr2 (9%bv : reg) eq_refl); exact Q8|].
    split; [rewrite (Hfr2 (3%bv : reg) eq_refl); exact Q3|]. split; [rewrite (Hfr2 (4%bv : reg) eq_refl); exact Q4|].
    split; [rewrite (Hfr2 (22%bv : reg) eq_refl); exact Q21|]. split; [rewrite (Hfr2 (25%bv : reg) eq_refl); exact Q24|].
    split; [rewrite (Hfr2 (20%bv : reg) eq_refl); exact Q19|]. split; [rewrite (Hfr2 (18%bv : reg) eq_refl); exact Q9|].
    split; [rewrite (Hfr2 (19%bv : reg) eq_refl); exact Q18|]. split; [rewrite (Hfr2 (23%bv : reg) eq_refl); exact Q22|].
    split; [rewrite (Hfr2 (24%bv : reg) eq_refl); exact Q23|]. split; [rewrite (Hfr2 (27%bv : reg) eq_refl); exact Q26|].
    split; [exact (LMEM_agree_scratch v C (iset_length s L) c r Mb mem3 HMb Hput AG' Hgrow)|].
    split; [exact (RETC_agree_scratch v C (mkW (iset_length s L) c r) Mb mem3 HRCb AG')|].
    split; [exact (MFRAME_trans v _ _ _ _ _ _ (MFRAME_trans v _ _ _ _ _ _ HFa HFb) HFc) | exact HA32].
  Qed.
  (** + 0xf48 .. + 0xf74: t4 := 30, t6 := 88(sp), ra := s0, a1 := flush, a0 := ZP, INITBITS, check := the result, mode := EXTRA *)
  Lemma exl_tc_post : forall s c r R2 mem3 A,
    LMEM v (mkW (iset_length s (wrap32 (ir_hold r))) c r) mem3 -> RINV (cv_NI v) (cv_NO v) r -> 0 <= A < 2 ^ 32 ->
    getr R2 10 = zw A -> getr R2 2 = zw (cv_sp v - 224) ->
    getr R2 8 = zw (cv_S v) -> getr R2 9 = zw (ir_left r) -> getr R2 3 = getr (cv_R0 v) 3 -> getr R2 4 = getr (cv_R0 v) 4 ->
    getr R2 22 = zw (cv_S v + 168) -> getr R2 25 = zw A6P_JTAB -> getr R2 20 = zw 16209 ->
    getr R2 18 = zw (ir_have r) -> getr R2 19 = zw (cv_P0 v + ir_put r) -> getr R2 27 = zw (cv_I0 v + ir_next r) ->
    exists R3,
      msteps DPImg.psegs (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf40))) mem3 s6p_rom)
        (mkst R3 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c)))
           (wbytes (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185)) s6p_rom)
      /\ LFIX v R3 /\ LVARS v (mkW s c (irset_bits (irset_hold r 0) 0)) R3.
  Proof using C.
    intros s c r R2 mem3 A HM3 RI HA B10 B2 P25 P8 P3 P4 P21 P24 P19 P9 P18 P26.
    open_ictx C. pose proof HM3 as HM3'. open_lmem HM3'. open_frame Mfr. open_rinv RI. unfold mapped in *.
    arm_symexP_open [(2, EVar 32%nat); (8, EVar 33%nat); (9, EVar 39%nat); (10, EVar 45%nat); (22, EAdd (EVar 33%nat) (ELit 168));
                (25, ELit AddrP.a_inflate_1); (20, ELit 16209);
                (18, EVar 36%nat); (19, EAdd (EVar 37%nat) (EVar 38%nat)); (27, EAdd (EVar 43%nat) (EVar 44%nat))]
      (ilSx [(addr! (AddrP.f_inflate + 0xf6c))] []) 16%nat (@nil bool) [RVal (ELit 18446744073709535436); RVal (EVar 35%nat); RVal (EVar 34%nat)]
      (@nil (Z * expr)) [(45%nat, 2 ^ 32)] v r [A] NoVals (famA c s)
      (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf40))) mem3 s6p_rom) R3 HR3 Hfr3 Hms3.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "ETP LEFT" G end.
    exists R3. split; [by_run Hms3|].
    unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr3 n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR3 n as G; rewrite G;
                first [ reflexivity | change 18446744073709535436 with ((-16180) mod 2 ^ 64); rewrite zw_neg_mod; reflexivity ] end
            | match goal with |- ?GG => idtac "ETP CLOSE LEFT" GG end ].
  Qed.
  (** the two stores after the call (check := A, mode := EXTRA), generic over the stored values *)
  Lemma exl_tail_mem : forall Y A c r M mem3,
    0 <= A < 2 ^ 32 -> RINV (cv_NI v) (cv_NO v) r ->
    LMEM v (mkW Y c r) mem3 -> RETC v (mkW Y c r) mem3 -> MFRAME v (ir_put r) (ir_put r) M mem3 ->
    LMEM v (mkW (iset_mode (iset_check Y A) EXTRA) c (irset_bits (irset_hold r 0) 0))
      (wbytes (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185))
    /\ RETC v (mkW (iset_mode (iset_check Y A) EXTRA) c (irset_bits (irset_hold r 0) 0))
      (wbytes (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185))
    /\ MFRAME v (ir_put r) (ir_put r) M
      (wbytes (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185)).
  Proof using C.
    intros Y A c r M mem3 HA RI HM3 HRC3 HF3.
    open_ictx C. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (HMc : LMEM v (mkW (iset_check Y A) c r) (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A))).
    { apply (LMEM_store_scalar v C Y c r _ mem3 40 _ HM3); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_check_h mem3 (cv_S v) _ Y A (lm_sc _ _ _ HM3)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HMd : LMEM v (mkW (iset_mode (iset_check Y A) EXTRA) c r)
                    (wbytes (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185))).
    { apply (LMEM_store_scalar v C (iset_check Y A) c r _ _ 8 _ HMc); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_mode_h _ (cv_S v) _ (iset_check Y A) EXTRA (lm_sc _ _ _ HMc)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    split; [apply (LMEM_regs v _ c r c _ _ HMd); reflexivity|].
    split; [apply (RETC_regs v (mkW Y c r)); [retc_tower C HRC3 | reflexivity]|].
    apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
    apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [exact HF3 | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
  Qed.
  Lemma el_s1_on : forall s h, hcrc_on s = true -> el_s1 s h = iset_check (iset_length s (wrap32 h)) (exl_crc2 s h).
  Proof using.
    intros s h Hon. unfold el_s1, exl_crc2. rewrite Hon.
    assert (E : is_check (iset_length s (wrap32 h)) = is_check s) by reflexivity.
    rewrite E. reflexivity.
  Qed.
  (** the three runs, joined *)
  Lemma exl_tail_run : forall s c r R M,
    hcrc_on s = true -> cv_hd v = 0 -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r ->
    ELJE v (is_flags s mod 2 ^ 32) c r R ->
    exists R3 mem3,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xef0))) M s6p_rom)
        (mkst R3 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c)))
           (wbytes (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 (exl_crc2 s (ir_hold r)))) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185)) s6p_rom)
      /\ LFIX v R3 /\ LVARS v (mkW s c (irset_bits (irset_hold r 0) 0)) R3
      /\ LMEM v (mkW (iset_length s (wrap32 (ir_hold r))) c r) mem3 /\ RETC v (mkW (iset_length s (wrap32 (ir_hold r))) c r) mem3
      /\ MFRAME v (ir_put r) (ir_put r) M mem3 /\ 0 <= exl_crc2 s (ir_hold r) < 2 ^ 32.
  Proof using C CRC ROMok.
    intros s c r R M Hon Hhd Hwr Hck HM HRC RI HJ.
    destruct (exl_tc_call s c r R M Hon Hhd Hwr Hck HM RI HJ) as (R1 & Hms1 & HC).
    change (wbytes (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (ir_hold r)))
              (zw (cv_sp v - 224 + 116)) (Z_to_le_bytes 1 (ir_hold r))) (zw (cv_sp v - 224 + 117)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 8)))
      with (exl_mb M (ir_hold r)) in Hms1.
    destruct (exl_tc_crc s c r R1 M Hck HM HRC RI HC)
      as (R2 & mem3 & Hms2 & B10 & B2 & P25 & P8 & P3 & P4 & P21 & P24 & P19 & P9 & P18 & P22 & P23 & P26 & HM3 & HRC3 & HF3 & HA).
    destruct (exl_tc_post s c r R2 mem3 _ HM3 RI HA B10 B2 P25 P8 P3 P4 P21 P24 P19 P9 P18 P26) as (R3 & Hms3 & HF & HV).
    exists R3, mem3. split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2 | exact Hms3]. }
    split; [exact HF|]. split; [exact HV|]. split; [exact HM3|]. split; [exact HRC3|]. split; [exact HF3|]. exact HA.
  Qed.
  Lemma exl_tail_crc : forall s c r R M,
    hcrc_on s = true -> cv_hd v = 0 -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ELJE v (is_flags s mod 2 ^ 32) c r R ->
    exists R1 M1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xef0))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M1 s6p_rom)
      /\ LFIX v R1 /\ LVARS v (mkW s c (irset_bits (irset_hold r 0) 0)) R1
      /\ LMEM v (mkW (iset_mode (el_s1 s (ir_hold r)) EXTRA) c (irset_bits (irset_hold r 0) 0)) M1
      /\ RETC v (mkW (iset_mode (el_s1 s (ir_hold r)) EXTRA) c (irset_bits (irset_hold r 0) 0)) M1
      /\ MFRAME v (ir_put r) (ir_put r) M M1 /\ 0 <= is_check (el_s1 s (ir_hold r)) < 2 ^ 64.
  Proof using C CRC ROMok.
    intros s c r R M Hon Hhd Hwr Hck HM HRC RI CI HJ.
    destruct (exl_tail_run s c r R M Hon Hhd Hwr Hck HM HRC RI HJ) as (R3 & mem3 & Hms & HF & HV & HM3 & HRC3 & HF3 & HA).
    destruct (exl_tail_mem _ _ c r M mem3 HA RI HM3 HRC3 HF3) as (HMd & HRCd & HFd).
    rewrite (el_s1_on s (ir_hold r) Hon).
    exists R3, (wbytes (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 (exl_crc2 s (ir_hold r)))) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185)).
    split; [exact Hms|]. split; [exact HF|]. split; [exact HV|]. split; [exact HMd|]. split; [exact HRCd|]. split; [exact HFd|].
    assert (E : is_check (iset_check (iset_length s (wrap32 (ir_hold r))) (exl_crc2 s (ir_hold r))) = exl_crc2 s (ir_hold r)) by reflexivity.
    rewrite E. clear - HA. lia.
  Qed.
End ExlCrc.
End FXG.
