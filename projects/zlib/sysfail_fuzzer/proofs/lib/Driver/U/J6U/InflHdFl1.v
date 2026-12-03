(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvKit InflateInvRun GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import IS6 IS6h InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import InflA_Check1 InflGzHcrc2 InflGzCom1 InflGzCom2 InflGzCrcB InflGzTm1 InflGzFlM InflGzFl1 InflGzFl2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import InflHdS InflHd1 InflHd2 InflHdTm1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache. Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms := symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx; symex_closed decl; lazymatch ms with | mkst ?regs ?pcw ?mem ?rom => let pcz := lazymatch pcw with | zw ?z => z | Z_to_bv 64 ?z => z | _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.StepTac.vm_eval (bv_unsigned pcw) end in let nv := symex_len pvals in let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in let ss0 := constr:(entry_state pcz pins vbx nv sok) in let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in lazymatch res with | (?ss1, ?scs) => let scsr := eval vm_compute in (rev scs) in let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in let Hsc := fresh "Hsc" in let Hpins := fresh "Hpins" in let Hvb := fresh "Hvb" in let Hfb := fresh "Hfb" in let Hsok := fresh "Hsok" in let Hinv := fresh "Hinv" in assert (Hsc : scs_denot segs mem EE scsr); [ idtac | let Hsc0 := fresh "Hsc0" in assert (Hsc0 : scs_denot segs mem EE scs) by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc); clear Hsc; rename Hsc0 into Hsc; assert (Hpins : pins_ok EE regs pins); [ idtac | assert (Hvb : vb_goals EE vbx); [ idtac | let fbv := eval vm_compute in (c_fb C) in assert (Hfb : fb_goals EE fbv); [ idtac | assert (Hsok : rg_goals segs mem EE sok); [ idtac | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom ss1 scs ltac:(vm_compute; reflexivity) ltac:(reflexivity) ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ]) Hsc Hpins Hvb Hfb Hsok) as (R & HR & Hfr & Hinv & Hms); clear Hsc Hpins Hvb Hfb Hsok; let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr; cbn [s_regs s_pc s_log] in HR, Hms, Hinv; symex_cbn_in Hms; symex_pc_lit_in Hms ] ] ] ] ] end end. Local Ltac arm_openP P C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms := let pins := eval vm_compute in (P ++ xpins) in let vb := eval vm_compute in (arm_vb ++ xvb) in let pv := eval cbn [arm_pvals app] in (arm_pvals v r ++ xvals) in symex_open s6u_segs C fuel dirs rds pins vb NoRegions pv rvals Fam F0' ms R HR Hfr Hms. Local Ltac arm_open C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms := arm_openP arm_pins C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms. Local Ltac ob_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto. Local Ltac ob_pins := cbn [pins_ok]; repeat match goal with | |- context [reg_of_nat (Z.to_nat ?z)] => let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in change (reg_of_nat (Z.to_nat z)) with n end; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto. Local Ltac ob_vb := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto. Local Ltac ob_fb := cbn [fb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto. Local Ltac ob_sok := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto. Local Ltac ob_sok_split := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end. Local Ltac ob_sok_one := try exact I; unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto. Local Ltac ob_sok_pc := lazymatch goal with |- rg_goal _ _ _ _ => ob_sok_one | |- True => exact I end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Lemma hstruct_off_S : forall v hb g, hctx6 v hb g -> cv_hd v + 80 <= cv_S v \/ cv_S v + 7176 <= cv_hd v.
Proof.
  intros v hb g HC. destruct HC as (HCf & _).
  destruct (Z_le_gt_dec (cv_hd v + 80) (cv_S v)) as [A | A]; [left; exact A|].
  destruct (Z_le_gt_dec (cv_S v + 7176) (cv_hd v)) as [B | B]; [right; exact B|].
  exfalso. destruct (HCf (Z.max (cv_hd v) (cv_S v))) as (_ & N2 & _); [unfold hfp6; left; lia|].
  apply N2. lia.
Qed.

Section FlTailH.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_fixa HF :=
    let X := fresh in pose proof HF as X; unfold LFIXa, INF_FRAME in X;
    destruct X as (G2 & G27 & G8 & G1 & G3 & G4).
  Ltac open_flje HJ :=
    let X := fresh in pose proof HJ as X; unfold FLJE in X;
    destruct X as (HF & G13 & G9 & G22 & G19 & G26 & G12); open_fixa HF.
  Ltac reg_close HR1 Hfr :=
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G; rewrite ?szwrap32_small by lia;
              first [ reflexivity | apply zw_neg_mod | f_equal; lia | match goal with |- ?GG => idtac "FLH REG" GG end ] end
          | lia
          | match goal with |- ?GG => idtac "FLH CLOSE LEFT" GG end ].

   
  Lemma flh_off : forall s c r R M hb g,
    Z.land (ir_hold r) 255 = 8 -> Z.land (ir_hold r) 57344 = 0 ->
    Z.land (ir_hold r) 512 = 0 \/ Z.land (is_wrap s) 4 = 0 -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g ->
    0 <= is_wrap s < 8 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> FLJE v c r R ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x7b4))) M s6u_rom)
        (mkst R1 (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x11c0)))
           (wbytes (wbytes M (zw (cv_S v + 28)) (Z_to_le_bytes 4 (ir_hold r))) (zw (cv_hd v))
                   (Z_to_le_bytes 4 (ir_hold r mod 2 ^ 9 / 2 ^ 8))) s6u_rom)
      /\ FLJM v r R1.
  Proof.
    intros s c r R M hb g Hm Hf Hoff Hhd HC HH Hwr HM RI HJ.
    pose proof (hfield_off_136 v hb g 0 4 HC ltac:(lia) ltac:(lia) ltac:(lia)) as Hsep136. pose proof (hstruct_off_S v hb g HC) as HsepS.
    open_flje HJ. open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. unfold mapped in *.
    pose proof (is6_head_h _ _ _ _ Msc) as C48.
    pose proof HH as HH'. destruct HH' as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _). unfold mapped in Hhmap.
    pose proof (is6_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b.
    assert (Hm' : ir_hold r mod 256 = 8) by (change 256 with (2 ^ 8); rewrite <- (Z.land_ones (ir_hold r) 8) by lia; exact Hm).
    destruct (Z.eq_dec (Z.land (ir_hold r) 512) 0) as [F0 | F1].
    - arm_openP flje_pins (ilSx [(addr! (AddrUS.f_inflate + 0x11c0))] []) 24%nat [false; true; false; true; true]
        [RVal (EVar 35%nat); RVal (EVar 45%nat); RVal (EVar 35%nat)]
        (@nil (Z * expr)) [(45%nat, 2 ^ 63)] v r [cv_hd v] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x7b4))) M s6u_rom) R1 HR1 Hfr Hms. 5: ob_sok_split. 5: ob_sok_pc. 5: ob_sok_pc. 5: ob_sok_pc. 5: ob_sok_pc. 5: ob_sok_pc. 5: ob_sok_pc. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "FLHO0 LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold FLJM, LFIX, INF_FRAME. reg_close HR1 Hfr.
    - assert (W0 : Z.land (is_wrap s) 4 = 0) by (destruct Hoff as [E|E]; [contradiction | exact E]).
      arm_openP flje_pins (ilSx [(addr! (AddrUS.f_inflate + 0x11c0))] []) 26%nat [false; true; false; true; false; true]
        [RVal (EVar 35%nat); RVal (EVar 46%nat); RVal (EVar 45%nat)]
        (@nil (Z * expr)) [(45%nat, 8); (46%nat, 2 ^ 63)] v r [is_wrap s; cv_hd v] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x7b4))) M s6u_rom) R1 HR1 Hfr Hms. 5: ob_sok_split. 5: ob_sok_pc. 5: ob_sok_pc. 5: ob_sok_pc. 5: ob_sok_pc. 5: ob_sok_pc. 5: ob_sok_pc. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "FLHO1 LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold FLJM, LFIX, INF_FRAME. reg_close HR1 Hfr.
  Qed.

   
  Lemma flh_tc_call : forall s c r R M hb g,
    Z.land (ir_hold r) 255 = 8 -> Z.land (ir_hold r) 57344 = 0 ->
    Z.land (ir_hold r) 512 <> 0 -> Z.land (is_wrap s) 4 <> 0 -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g ->
    0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> FLJE v c r R ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x7b4))) M s6u_rom)
        (mkst R1 (Z_to_bv 64 AddrUS.f_crc32)
           (wbytes (wbytes (wbytes (wbytes M (zw (cv_S v + 28)) (Z_to_le_bytes 4 (ir_hold r)))
              (zw (cv_hd v)) (Z_to_le_bytes 4 (ir_hold r mod 2 ^ 9 / 2 ^ 8)))
              (zw (cv_sp v - 256 + 148)) (Z_to_le_bytes 1 (ir_hold r))) (zw (cv_sp v - 256 + 149)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 8))) s6u_rom)
      /\ CCALL v (addr! (AddrUS.f_inflate + 0x11a8)) (is_check s) 2 R1 /\ FCALL v r R1.
  Proof.
    intros s c r R M hb g Hm Hf F1 W1 Hhd HC HH Hwr Hck HM RI HJ.
    pose proof (hfield_off_136 v hb g 0 4 HC ltac:(lia) ltac:(lia) ltac:(lia)) as Hsep136. pose proof (hstruct_off_S v hb g HC) as HsepS.
    assert (Hsep148 : cv_sp v - 256 + 150 <= cv_hd v \/ cv_hd v + 4 <= cv_sp v - 256 + 136).
    { destruct HC as (HCf & _).
      destruct (Z_le_gt_dec (cv_sp v - 256 + 150) (cv_hd v)) as [A | A]; [left; exact A|].
      destruct (Z_le_gt_dec (cv_hd v + 4) (cv_sp v - 256 + 136)) as [B | B]; [right; exact B|].
      exfalso. destruct (HCf (Z.max (cv_hd v) (cv_sp v - 256 + 136))) as (N1 & _); [unfold hfp6; left; lia|].
      apply N1. unfold INF_FRAME, INF_SCRATCH. lia. }
    open_flje HJ. open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. unfold mapped in *.
    pose proof (is6_head_h _ _ _ _ Msc) as C48.
    pose proof HH as HH'. destruct HH' as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _). unfold mapped in Hhmap.
    pose proof (is6_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b. pose proof (is6_check_h _ _ _ _ Msc) as C32.
    assert (Hm' : ir_hold r mod 256 = 8) by (change 256 with (2 ^ 8); rewrite <- (Z.land_ones (ir_hold r) 8) by lia; exact Hm).
    arm_openP flje_pins ilS 34%nat [false; true; false; true; false; false; true]
      [RVal (EVar 35%nat); RVal (EVar 47%nat); RVal (EVar 45%nat); RVal (EVar 46%nat)]
      (@nil (Z * expr)) [(45%nat, 8); (46%nat, 2 ^ 64); (47%nat, 2 ^ 63)] v r [is_wrap s; is_check s; cv_hd v] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x7b4))) M s6u_rom) R1 HR1 Hfr1 Hms1. 5: ob_sok_split. 5: ob_sok_pc. 5: ob_sok_pc. 5: ob_sok_pc. 5: ob_sok_pc. 5: ob_sok_pc. 5: ob_sok_pc. 5: ob_sok_pc. 5: ob_sok_pc. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "FLHTC LEFT" G end.
    exists R1. split; [by_run Hms1|].
    unfold CCALL, FCALL. repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR1 n as G; rewrite G; first [reflexivity | f_equal; lia] end
            | match goal with |- ?GG => idtac "FLHTC CLOSE LEFT" GG end ].
  Qed.
End FlTailH.
End FXG.
