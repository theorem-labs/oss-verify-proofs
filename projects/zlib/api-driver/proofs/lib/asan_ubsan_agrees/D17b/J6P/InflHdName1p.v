(*         (P2-E13,           ): the P twin of                   (          , E13): NAME's byte loop with a gz_header,
   made from J6P/InflHdCom1p by                       on P the NAME loop (+ 0x11bc .. + 0x1208,        's InflGzName1p)
   is COMMENT's instruction for instruction, at head->name (H + 40) and name_max (H + 48). Part A + 0x11bc .. + 0x11f4
   (stores length + 1 at + 0x11ec and the byte at name + length at + 0x11f0), part B + 0x11f4 .. + 0x11bc / + 0x1208. *)
(*             (              ,      speed fix,           ; statements unchanged, proof text only): step 1 cleanup ::= idtac
   (local); each symbolic run with symex's five side conditions in separate sentences (text-local symex_open /
   arm_symexP_open, the form of          's Ifw1 41f24d76); the Section lemmas pinned Proof using (their arity as built). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import IS6hp InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflA_Check1p InflGzCom1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdSp InflHd1p InflHdCom1p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(*      (           , the method of          's Ifw1         ): SymEx2Tac.symex with its five side-condition assertions left
   OPEN as goals 1-5 (scs, pins, vb, fb, sok); the main branch (symex_sound, R HR Hfr Hms) is finished in the same sentence.
   ob_sc .. ob_sok are the tactics symex runs in those assert branches, word for word; a caller proves them in separate
   sentences, last goal first. arm_symexP_open is InflArmLib6p.arm_symexP word for word over symex_open. The engine is
   unchanged. *)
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
Local Ltac arm_symexP_open P C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  let pins := eval vm_compute in (P ++ xpins) in
  let vb := eval vm_compute in (arm_vb ++ xvb) in
  let pv := eval cbn [arm_pvals app] in (arm_pvals v r ++ xvals) in
  symex_open DPImg.psegs C fuel dirs rds pins vb NoRegions pv rvals Fam F0' ms R HR Hfr Hms.
Ltac open_hrep6 HH :=
  destruct HH as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & Ctext & Ctime & Cxfl & Cos & Cext & Cxl & Cxm & Cnm & Cnmm & Ccm
                  & Ccmm & Chcrc & Cdone & Rtime & Rxl & Rxm & Rnmm & Rcmm & Rtext & Rxfl & Ros & Rhcrc & Rdone & Bx & Bn & Bc).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition ilNmA : cfg := ilSx [(addr! (AddrP.f_inflate + 0x11ec))] [AV (EAdd (EVar 43%nat) (EVar 45%nat)) 0 1 0 (EVar 45%nat)].
Definition ilNmB : cfg := ilSx [(addr! (AddrP.f_inflate + 0x11b4)); (addr! (AddrP.f_inflate + 0x1200))] [].

Section NameLoopH.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_fixc HF :=
    let X := fresh in pose proof HF as X; unfold LFIXc, INF_FRAME in X;
    destruct X as (G2 & G25 & G10 & G11 & G21 & G31 & G29 & G24 & G3 & G4).

  Ltac nmh_reg HR1 Hfr Hbm :=
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G; rewrite ?szwrap32_small by lia;
              first [ reflexivity | f_equal; lia | cbn [famA]; rewrite Hbm; reflexivity
                    | cbn [famA]; rewrite Z.add_0_r, Hbm; reflexivity
                    | match goal with |- ?GG => idtac "CMH REG" GG end ] end ].
  Ltac nmh_close HR1 Hfr Hbm :=
    unfold CMLx, LFIXc, INF_FRAME; repeat match goal with |- _ /\ _ => split end;
    first [ nmh_reg HR1 Hfr Hbm
          | intros; discriminate
          | intros _; nmh_reg HR1 Hfr Hbm
          | match goal with |- ?GG => idtac "CMH CLOSE LEFT" GG end ].

  Ltac nmh_open HL HM RI CI :=
    destruct HL as ((HF & G9 & G18 & G1 & G22 & G23 & G26 & G12 & G8 & G27) & G14); open_fixc HF;
    open_ictx C; open_lmem HM; open_rinv RI; open_cinv CI; unfold mapped in *.

  (** part A, the buffer present and length < max: both stores *)
  Lemma nmh_A2 : forall s c r k R M hb g l,
    LMEM v (mkW s c r) M -> cv_hd v <> 0 -> hrep6 M (cv_hd v) hb g -> gzh_name g = Some l ->
    0 <= is_length s < gzh_name_max g -> gzh_name_max g <= zlength l ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    0 <= k < ir_have r -> CML v r k R ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x11b4))) M s6p_rom)
        (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x11ec)))
           (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (is_length s + 1)))
                   (zw (hb_n hb + is_length s)) (Z_to_le_bytes 1 (arr_get (ic_input c) (ir_next r + k)))) s6p_rom)
      /\ CMLx v r k R1 /\ getr R1 13 = zw (k + 1) /\ getr R1 20 = zw (arr_get (ic_input c) (ir_next r + k)).
  Proof using fx v C.
    intros s c r k R M hb g l HM Hhd HH Ec Hln Hfit RI CI Hk HL. nmh_open HL HM RI CI.
    pose proof (is6p_head_h _ _ _ _ Msc) as C48. pose proof (is6p_length_h _ _ _ _ Msc) as C92.
    pose proof HH as HH'. open_hrep6 HH'. rewrite Ec in Cnm, Bn. cbn [optr obuf6] in Cnm, Bn.
    destruct Bn as (Bp0 & Bp1 & Bp2 & Bpoff & Bpf & Bpc & Bpm).
    pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r + k) < 256) by (apply Cinb; clear - Hk Rnx0 Rhv0 Rnh; lia).
    assert (Hbm : bmod (arr_get (ic_input c)) (ir_next r + k) = arr_get (ic_input c) (ir_next r + k))
      by (unfold bmod; apply Z.mod_small; exact Hby).
    arm_symexP_open cml_pins ilNmA 24%nat [false; false; false]
      [RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31); (47%nat, 2 ^ 63); (48%nat, 2 ^ 63); (49%nat, 2 ^ 32); (50%nat, 2 ^ 32)] v r
      [ir_next r + k; k; cv_hd v; hb_n hb; is_length s; gzh_name_max g] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x11b4))) M s6p_rom) R1 HR1 Hfr Hms.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "NMA2 LEFT" G end.
    change (famA c s 0 (ir_next r + k)) with (bmod (arr_get (ic_input c)) (ir_next r + k)) in Hms. rewrite Hbm in Hms.
    exists R1. split; [by_run Hms|]. split; [nmh_close HR1 Hfr Hbm|].
    split; [nmh_reg HR1 Hfr Hbm|].
    symex_reg HR1 (20%bv : reg) as A19. rewrite A19. cbn [famA]. rewrite Hbm. reflexivity.
  Qed.

  (** part A, the buffer present and length >= max: no store *)
  Lemma nmh_A1 : forall s c r k R M hb g l,
    LMEM v (mkW s c r) M -> cv_hd v <> 0 -> hrep6 M (cv_hd v) hb g -> gzh_name g = Some l ->
    0 <= is_length s < 2 ^ 32 -> gzh_name_max g <= is_length s -> gzh_name_max g <= zlength l ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    0 <= k < ir_have r -> CML v r k R ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x11b4))) M s6p_rom)
        (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x11ec))) M s6p_rom)
      /\ CMLx v r k R1 /\ getr R1 13 = zw (k + 1) /\ getr R1 20 = zw (arr_get (ic_input c) (ir_next r + k)).
  Proof using fx v C.
    intros s c r k R M hb g l HM Hhd HH Ec Hlr Hln Hfit RI CI Hk HL. nmh_open HL HM RI CI.
    pose proof (is6p_head_h _ _ _ _ Msc) as C48. pose proof (is6p_length_h _ _ _ _ Msc) as C92.
    pose proof HH as HH'. open_hrep6 HH'. rewrite Ec in Cnm, Bn. cbn [optr obuf6] in Cnm, Bn.
    destruct Bn as (Bp0 & Bp1 & Bp2 & Bpoff & Bpf & Bpc & Bpm).
    pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r + k) < 256) by (apply Cinb; clear - Hk Rnx0 Rhv0 Rnh; lia).
    assert (Hbm : bmod (arr_get (ic_input c)) (ir_next r + k) = arr_get (ic_input c) (ir_next r + k))
      by (unfold bmod; apply Z.mod_small; exact Hby).
    arm_symexP_open cml_pins ilNmA 24%nat [false; false; true]
      [RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31); (47%nat, 2 ^ 63); (48%nat, 2 ^ 63); (49%nat, 2 ^ 32); (50%nat, 2 ^ 32)] v r
      [ir_next r + k; k; cv_hd v; hb_n hb; is_length s; gzh_name_max g] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x11b4))) M s6p_rom) R1 HR1 Hfr Hms.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: try (apply szw_le_mono; clear - Hlr Hln Hfit Bp2 Rnmm; lia).
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "NMA1 LEFT" G end.
    exists R1. split; [by_run Hms|]. split; [nmh_close HR1 Hfr Hbm|].
    split; [nmh_reg HR1 Hfr Hbm|].
    symex_reg HR1 (20%bv : reg) as A19. rewrite A19. cbn [famA]. rewrite Hbm. reflexivity.
  Qed.

  (** part A, no buffer (head->name = NULL): no store *)
  Lemma nmh_A0 : forall s c r k R M hb g,
    LMEM v (mkW s c r) M -> cv_hd v <> 0 -> hrep6 M (cv_hd v) hb g -> gzh_name g = None ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    0 <= k < ir_have r -> CML v r k R ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x11b4))) M s6p_rom)
        (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x11ec))) M s6p_rom)
      /\ CMLx v r k R1 /\ getr R1 13 = zw (k + 1) /\ getr R1 20 = zw (arr_get (ic_input c) (ir_next r + k)).
  Proof using fx v C.
    intros s c r k R M hb g HM Hhd HH Ec RI CI Hk HL. nmh_open HL HM RI CI.
    pose proof (is6p_head_h _ _ _ _ Msc) as C48.
    pose proof HH as HH'. open_hrep6 HH'. rewrite Ec in Cnm. cbn [optr] in Cnm.
    pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r + k) < 256) by (apply Cinb; clear - Hk Rnx0 Rhv0 Rnh; lia).
    assert (Hbm : bmod (arr_get (ic_input c)) (ir_next r + k) = arr_get (ic_input c) (ir_next r + k))
      by (unfold bmod; apply Z.mod_small; exact Hby).
    arm_symexP_open cml_pins ilNmA 24%nat [false; true]
      [RVal (EVar 47%nat); RVal (ELit 0)] (@nil (Z * expr))
      [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31); (47%nat, 2 ^ 63)] v r
      [ir_next r + k; k; cv_hd v] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x11b4))) M s6p_rom) R1 HR1 Hfr Hms.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "NMA0 LEFT" G end.
    exists R1. split; [by_run Hms|]. split; [nmh_close HR1 Hfr Hbm|].
    split; [nmh_reg HR1 Hfr Hbm|].
    symex_reg HR1 (20%bv : reg) as A19. rewrite A19. cbn [famA]. rewrite Hbm. reflexivity.
  Qed.

  (** part B: the step from + 0x12dc (k += 1; exit on a 0 byte or k + 1 = have) *)
  Lemma nmh_B : forall s c r k b R M,
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    0 <= k < ir_have r -> 0 <= b < 256 -> CMLx v r k R -> getr R 13 = zw (k + 1) -> getr R 20 = zw b ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x11ec))) M s6p_rom)
        (mkst R1 (Z_to_bv 64 (if negb (b =? 0) && (k + 1 <? ir_have r)
                              then addr! (AddrP.f_inflate + 0x11b4) else addr! (AddrP.f_inflate + 0x1200))) M s6p_rom)
      /\ CMLx v r (k + 1) R1
      /\ (negb (b =? 0) && (k + 1 <? ir_have r) = true -> getr R1 14 = zw (k + 1 + 1))
      /\ getr R1 20 = zw b.
  Proof using fx v C.
    intros s c r k b R M HM RI CI Hk Hb HL H13 H19.
    destruct HL as (HF & G9 & G18 & G1 & G22 & G23 & G26 & G12 & G8 & G27). open_fixc HF.
    open_ictx C. open_lmem HM. open_rinv RI. open_cinv CI. unfold mapped in *.
    destruct (Z.eqb_spec b 0) as [B0 | B1]; cbn [negb andb].
    - arm_symexP_open cmh_pinsB ilNmB 12%nat [true] (@nil (option expr)) (@nil (Z * expr))
        [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31); (47%nat, 256)] v r [ir_next r + k; k; b] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x11ec))) M s6p_rom) R1 HR1 Hfr Hms.
      5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "NMB0 LEFT" G end.
      exists R1. split; [by_run Hms|]. split; [nmh_close HR1 Hfr B0|].
      split; [intros; discriminate|]. nmh_reg HR1 Hfr B0.
    - destruct (Z.ltb_spec (k + 1) (ir_have r)) as [K1 | K1]; cbn [andb].
      + arm_symexP_open cmh_pinsB ilNmB 12%nat [false; true] (@nil (option expr)) (@nil (Z * expr))
          [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31); (47%nat, 256)] v r [ir_next r + k; k; b] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x11ec))) M s6p_rom) R1 HR1 Hfr Hms.
        5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        all: try arm_side.
        all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "NMB1 LEFT" G end.
        exists R1. split; [by_run Hms|]. split; [nmh_close HR1 Hfr B1|].
        split; [intros _; nmh_reg HR1 Hfr B1|]. nmh_reg HR1 Hfr B1.
      + arm_symexP_open cmh_pinsB ilNmB 12%nat [false; false] (@nil (option expr)) (@nil (Z * expr))
          [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31); (47%nat, 256)] v r [ir_next r + k; k; b] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x11ec))) M s6p_rom) R1 HR1 Hfr Hms.
        5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        all: try arm_side.
        all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "NMB2 LEFT" G end.
        exists R1. split; [by_run Hms|]. split; [nmh_close HR1 Hfr B1|].
        split; [intros; discriminate|]. nmh_reg HR1 Hfr B1.
  Qed.
End NameLoopH.
End FXG.
