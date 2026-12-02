From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem TreeMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrApi6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWin6aA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWinF6aC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWinF6aR.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWinF6aK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWinF6aFa.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac fo_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac fo_pins := cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac fo_vb := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac fo_fb := cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac fo_sok := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac fo_acc := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac fo_acc_pre := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac fo_sok_pre := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end.
Local Ltac fo_sok_one := try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac fo_sc_pre := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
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
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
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
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
Local Ltac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.fwa_lia ::=
  first [ (keep_arith; first [lia | Z.div_mod_to_equations; lia])
        | lia
        | Z.div_mod_to_equations; lia
        | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.hidden ?P |- _ =>
            solve [ let H' := fresh "UH" in pose proof (H : P) as H'; first [lia | Z.div_mod_to_equations; lia] ] end ].
Local Ltac symex_read_hook ::= sh_rd.
Local Ltac symexF_acc_hook0 ::= fwf_hook.

Local Ltac feed H :=
  repeat lazymatch type of H with
         | ?A -> ?B =>
             lazymatch type of A with Prop => idtac end;
             let h := fresh "h" in assert (h : A) by first [assumption | lia]; specialize (H h); clear h
         end.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (zp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zs_ptrs) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.
Variable ROM : (word -> option byte) -> Prop.
Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Hypothesis Hret : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok ra.
Hypothesis HFW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.fw_pre OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_STK mem S sp p zp ds.
Hypothesis HF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aK.FWF RNG S sp p zp ds.
Hypothesis HD2 : 2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p.
Hypothesis PV2 : 2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.rom_local6a ROM.
Hypothesis HUB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.ub_pre S p zp.
Hypothesis HSHW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.SHW S p zp ds sp mem.
Hypothesis HAM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FWAM S p zp ds sp.
Hypothesis AMEMSET : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeFk6a.asan_memset_run6aFk.
Hypothesis HUBT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.UBT S p.

Local Abbreviation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p).
Local Abbreviation PV := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p).
Local Abbreviation HD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p).
Local Abbreviation strm := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p).
Local Abbreviation INP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zp_in zp).
Local Abbreviation ws := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size ds).
Local Abbreviation hs := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_size ds).
Local Abbreviation LF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LF S sp p ds).
Hypothesis HLFimg : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges LF x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI -> False.
Local Abbreviation RI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.RI mem S sp p zp ds ra regs0 ROM).
Local Abbreviation CSTL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL ds).
Local Abbreviation LREGSA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSA S sp).
Local Abbreviation LREGSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSP S sp).
Local Abbreviation SHW_RI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.SHW_RI mem S sp p zp ds ra regs0 ROM HFW HSHW HAM HLFimg).
Local Abbreviation RI_updW := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.RI_updW mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_high_water :=
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.RI_high_water mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).

Local Ltac open_fw := open_fwpre HFW;
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *.
Local Ltac apart i j := apart_of HFW i j.
Local Ltac open_slots H :=
  repeat match type of H with
         | ?A /\ ?B => let C := fresh "SL" in destruct H as [C H]; try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell in C
         end.
Local Ltac open_ri HRI :=
  let Hz := fresh "Hz" in let Hfs := fresh "Hfs" in let Hfl := fresh "Hfl" in
  let MF := fresh "MF" in let MS := fresh "MS" in let MW := fresh "MW" in let MP := fresh "MP" in
  let MH := fresh "MH" in let MZ := fresh "MZ" in
  pose proof HRI as (Hz & Hfs & Hfl & MF & MS & MW & MP & MH & MZ & _);
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE
    in MF, MS, MW, MP, MH, MZ;
  let Hfl1 := fresh "Hfl1" in let Hfl2 := fresh "Hfl2" in destruct Hfl as [Hfl1 Hfl2];
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.fl_list1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.fl_list2 in Hfl1, Hfl2; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.slots] in Hfl1, Hfl2;
  open_slots Hfl1; open_slots Hfl2;
  let SH := fresh "SH" in pose proof (SHW_RI _ _ HRI) as SH;
  let RTC := fresh "RTC" in let TB := fresh "TB" in let SSS := fresh "SSS" in let SSW := fresh "SSW" in
  let SSP := fresh "SSP" in let SSH := fresh "SSH" in let SSZ := fresh "SSZ" in
  destruct SH as (RTC & TB & SSS & SSW & SSP & SSH & SSZ & _);
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in SSS, SSZ;
  let AMS := fresh "AMS" in let AMW := fresh "AMW" in let AMP := fresh "AMP" in let AMH := fresh "AMH" in
  let AMZ := fresh "AMZ" in
  pose proof HAM as (AMS & AMW & AMP & AMH & AMZ & _);
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in AMS, AMW, AMP, AMH, AMZ.

Local Ltac regkeep Hfr := lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr _ ?r = _ => rewrite (Hfr r eq_refl) end.

Local Ltac div_lia :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
             repeat match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.hidden ((0 <= _ /\ _ <= 2147450880) \/ _) |- _ => unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.hidden in H end;
             Z.div_mod_to_equations; lia) ].

Local Ltac side_only tac := lazymatch goal with _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _ |- _ => idtac | |- _ => tac end.
Local Ltac ubs_close :=
  side_only ltac:(repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end;
                  first [ lia | cbn; lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia
                        | Z.div_mod_to_equations; lia ]).

Local Ltac hw_close :=
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.fam] in *; change (2 ^ 1) with 2 in *;
  first [ assumption | (keep_arith; first [lia | Z.div_mod_to_equations; lia]) | fam_bounds | sh_rd | symex_read_auto | fwa_rd | symex_sok_auto | symex_store_auto | zcond_close
        | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | div_lia
        | fwa_unhide; lia ].

Lemma hw_memsetA : forall regs m s off n (raw : Z),
  RI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> CSTL s ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw raw -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + -288) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + off) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw n -> 0 <= raw < 2 ^ 64 -> raw mod 2 = 0 ->
  0 <= off -> 0 <= n -> off + n <= 2 * ws ->
  let w' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_fill (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) off n 0 in
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memset) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw raw) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ RI m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_window s w') /\ CSTL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_window s w')
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_mem_clob = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using AMEMSET HAM HD2 HF HFW HLFimg HSHW PV2 ROM_local.
  exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aFa.hw_memsetA_h fx mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 ROM_local HSHW HAM AMEMSET HLFimg).
Qed.

Definition HWR0 : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 104)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 104)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 41); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 42)].
Definition HWR1 : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  HWR0 ++ [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 180)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 43); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 44)].
Definition HWR2 : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  HWR1 ++ [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 96)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 96)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34)].

Local Ltac run_hw s dirs rds :=
  let pins := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LPA in
  let rdv := eval vm_compute in rds in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs ?pc ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCA 60%nat dirs rdv pins
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 65537); (42%nat, 2 ^ 64); (43%nat, 65537);
       (44%nat, 65537)] NoRegions
      [S; sp; W; PV; HD; strm; INP; ws; hs; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window_size s; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water s; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s] NoVals
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.fam (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s))) F0'
      RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms; lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.

Local Ltac open_hw HRI HW HK HL :=
  open_fw; open_wf HW;
  let Kwl := fresh "Kwl" in let Kpl := fresh "Kpl" in let Khl := fresh "Khl" in let Kin := fresh "Kin" in
  let Kwr := fresh "Kwr" in let Kws := fresh "Kws" in let Khs := fresh "Khs" in
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs);
  let AMB := fresh "AMB" in pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB;
  let UB := fresh "UB" in pose proof HUB as UB;
  destruct UB as [US8 US1 UST1 UST8 UHD2 UPV2 UINP];
  let UWIN1 := fresh "UWIN1" in pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.ubt_win1 _ _ HUBT) as UWIN1;
  pose proof HL as ((P2 & P8 & P9 & P19 & P23 & P24 & P25 & P26 & P27) & P1);
  open_ri HRI;
  lazymatch goal with Hz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.zst _ _ _ _ _ _ _ _ _ |- _ =>
    let C5952 := fresh "C5952" in let C104 := fresh "C104" in let C172 := fresh "C172" in
    let C180 := fresh "C180" in let C96 := fresh "C96" in
    cellS Hz dsl_high_water C5952; cellS Hz dsl_window_size C104; cellS Hz dsl_strstart C172;
    cellS Hz dsl_lookahead C180; cellS Hz dsl_window C96;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell in C5952, C104, C172, C180, C96
  end;
  apart 0%nat 1%nat; apart 0%nat 2%nat; apart 1%nat 2%nat.

Lemma hw_doneA : forall regs m s,
  RI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> CSTL s -> LREGSA regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window_size s <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water s ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x914)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0xa34)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + -288)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aC.fwk = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAM HD2 HF HFW HLFimg HSHW HUB HUBT PV2.
  exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aFa.hw_doneA_h fx mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 HUB HSHW HAM HUBT HLFimg).
Qed.

Local Ltac reg_goal HR Hfr :=
  first [ regkeep Hfr; assumption
        | let Ax := fresh "Ax" in lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr _ ?r = _ => symex_reg HR r as Ax end;
          rewrite Ax; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia; rewrite ?Z.mod_small by lia; first [reflexivity | f_equal; lia] ].

Local Ltac hw_regs :=
  lazymatch goal with HR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _, Hfr : forall r : reg, _, Hms : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|]; repeat split; first [reg_goal HR Hfr | fr_weak Hfr]
  end.

Lemma hw_call1A : forall regs m s,
  RI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> CSTL s -> LREGSA regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water s < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window_size s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water s < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s ->
  let curr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s in
  let init := if 258 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window_size s - curr then 258 else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window_size s - curr in
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x914)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memset) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x9ac)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + -288)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + curr) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw init
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw init /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw curr
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5952) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5952)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aC.fwk = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAM HD2 HF HFW HLFimg HSHW HUB HUBT PV2.
  exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aFa.hw_call1A_h fx mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 HUB HSHW HAM HUBT HLFimg).
Qed.

Lemma hw_call2A : forall regs m s,
  RI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> CSTL s -> LREGSA regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water s < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window_size s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water s ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water s < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s + 258 ->
  let init := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s + 258 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water s in
  let init := if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window_size s - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water s <? init then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window_size s - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water s else init in
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x914)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memset) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0xa14)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + -288)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water s) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw init
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw init
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5952) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5952)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aC.fwk = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAM HD2 HF HFW HLFimg HSHW HUB HUBT PV2.
  intros regs m s HRI HW HK HL Hlt Hc1 Hc2 init0 init. subst init init0. open_hw HRI HW HK HL.
  clear HROM. fwa_hide.
  replace (if ds_window_size s - ds_high_water s <? ds_strstart s + ds_lookahead s + 258 - ds_high_water s
           then ds_window_size s - ds_high_water s else ds_strstart s + ds_lookahead s + 258 - ds_high_water s)
    with (if ds_strstart s + ds_lookahead s + 258 - ds_high_water s <? ds_window_size s - ds_high_water s
          then ds_strstart s + ds_lookahead s + 258 - ds_high_water s else ds_window_size s - ds_high_water s)
    by (destruct (Z.ltb_spec (ds_window_size s - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)),
                 (Z.ltb_spec (ds_strstart s + ds_lookahead s + 258 - ds_high_water s) (ds_window_size s - ds_high_water s));
        lia).
  destruct (Z.ltb_spec (ds_strstart s + ds_lookahead s + 258 - ds_high_water s) (ds_window_size s - ds_high_water s))
    as [I1|I1].
  - run_hw s [false; false; false; false; false; true; false; false; false; false; true] HWR2.
    6: fo_acc_pre.
    21: try symexF_acc.
    20: try symexF_acc.
    19: try symexF_acc.
    18: try symexF_acc.
    17: try symexF_acc.
    16: try symexF_acc.
    15: try symexF_acc.
    14: try symexF_acc.
    13: try symexF_acc.
    12: try symexF_acc.
    11: try symexF_acc.
    10: try symexF_acc.
    9: try symexF_acc.
    8: try symexF_acc.
    7: try symexF_acc.
    6: try symexF_acc.
    5: fo_sok_pre.
    12: fo_sok_one.
    11: fo_sok_one.
    10: fo_sok_one.
    9: fo_sok_one.
    8: fo_sok_one.
    7: fo_sok_one.
    6: fo_sok_one.
    5: fo_sok_one.
    4: fo_fb. 3: fo_vb. 2: fo_pins.
    1: fo_sc_pre.
    27: symex_cbn; symex_auto.
    26: symex_cbn; symex_auto.
    25: symex_cbn; symex_auto.
    24: symex_cbn; symex_auto.
    23: symex_cbn; symex_auto.
    22: symex_cbn; symex_auto.
    21: symex_cbn; symex_auto.
    20: symex_cbn; symex_auto.
    19: symex_cbn; symex_auto.
    18: symex_cbn; symex_auto.
    17: symex_cbn; symex_auto.
    16: symex_cbn; symex_auto.
    15: symex_cbn; symex_auto.
    14: symex_cbn; symex_auto.
    13: symex_cbn; symex_auto.
    12: symex_cbn; symex_auto.
    11: symex_cbn; symex_auto.
    10: symex_cbn; symex_auto.
    9: symex_cbn; symex_auto.
    8: symex_cbn; symex_auto.
    7: symex_cbn; symex_auto.
    6: symex_cbn; symex_auto.
    5: symex_cbn; symex_auto.
    4: symex_cbn; symex_auto.
    3: symex_cbn; symex_auto.
    2: symex_cbn; symex_auto.
    1: symex_cbn; symex_auto.
    17: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    16: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    15: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    14: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    13: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    12: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    11: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    10: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    9: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    8: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    7: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    6: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    5: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    4: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    3: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    2: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    1: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    fwa_unhide. hw_regs.
  - run_hw s [false; false; false; false; false; true; false; false; false; false; false] HWR2.
    6: fo_acc_pre.
    21: try symexF_acc.
    20: try symexF_acc.
    19: try symexF_acc.
    18: try symexF_acc.
    17: try symexF_acc.
    16: try symexF_acc.
    15: try symexF_acc.
    14: try symexF_acc.
    13: try symexF_acc.
    12: try symexF_acc.
    11: try symexF_acc.
    10: try symexF_acc.
    9: try symexF_acc.
    8: try symexF_acc.
    7: try symexF_acc.
    6: try symexF_acc.
    5: fo_sok_pre.
    12: fo_sok_one.
    11: fo_sok_one.
    10: fo_sok_one.
    9: fo_sok_one.
    8: fo_sok_one.
    7: fo_sok_one.
    6: fo_sok_one.
    5: fo_sok_one.
    4: fo_fb. 3: fo_vb. 2: fo_pins.
    1: fo_sc_pre.
    27: symex_cbn; symex_auto.
    26: symex_cbn; symex_auto.
    25: symex_cbn; symex_auto.
    24: symex_cbn; symex_auto.
    23: symex_cbn; symex_auto.
    22: symex_cbn; symex_auto.
    21: symex_cbn; symex_auto.
    20: symex_cbn; symex_auto.
    19: symex_cbn; symex_auto.
    18: symex_cbn; symex_auto.
    17: symex_cbn; symex_auto.
    16: symex_cbn; symex_auto.
    15: symex_cbn; symex_auto.
    14: symex_cbn; symex_auto.
    13: symex_cbn; symex_auto.
    12: symex_cbn; symex_auto.
    11: symex_cbn; symex_auto.
    10: symex_cbn; symex_auto.
    9: symex_cbn; symex_auto.
    8: symex_cbn; symex_auto.
    7: symex_cbn; symex_auto.
    6: symex_cbn; symex_auto.
    5: symex_cbn; symex_auto.
    4: symex_cbn; symex_auto.
    3: symex_cbn; symex_auto.
    2: symex_cbn; symex_auto.
    1: symex_cbn; symex_auto.
    17: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    16: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    15: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    14: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    13: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    12: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    11: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    10: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    9: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    8: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    7: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    6: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    5: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    4: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    3: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    2: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    1: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    fwa_unhide. hw_regs.
Qed.

Lemma hw_skipA : forall regs m s,
  RI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> CSTL s -> LREGSA regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water s < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window_size s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s + 258 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water s ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x914)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0xa34)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + -288)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aC.fwk = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAM HD2 HF HFW HLFimg HSHW HUB HUBT PV2.
  intros regs m s HRI HW HK HL Hlt Hc. open_hw HRI HW HK HL.
  clear HROM. fwa_hide.
  run_hw s [false; false; false; false; false; true; true] HWR1.
  6: fo_acc_pre.
  17: try symexF_acc.
  16: try symexF_acc.
  15: try symexF_acc.
  14: try symexF_acc.
  13: try symexF_acc.
  12: try symexF_acc.
  11: try symexF_acc.
  10: try symexF_acc.
  9: try symexF_acc.
  8: try symexF_acc.
  7: try symexF_acc.
  6: try symexF_acc.
  5: fo_sok_pre.
  11: fo_sok_one.
  10: fo_sok_one.
  9: fo_sok_one.
  8: fo_sok_one.
  7: fo_sok_one.
  6: fo_sok_one.
  5: fo_sok_one.
  4: fo_fb. 3: fo_vb. 2: fo_pins.
  1: fo_sc_pre.
  19: symex_cbn; symex_auto.
  18: symex_cbn; symex_auto.
  17: symex_cbn; symex_auto.
  16: symex_cbn; symex_auto.
  15: symex_cbn; symex_auto.
  14: symex_cbn; symex_auto.
  13: symex_cbn; symex_auto.
  12: symex_cbn; symex_auto.
  11: symex_cbn; symex_auto.
  10: symex_cbn; symex_auto.
  9: symex_cbn; symex_auto.
  8: symex_cbn; symex_auto.
  7: symex_cbn; symex_auto.
  6: symex_cbn; symex_auto.
  5: symex_cbn; symex_auto.
  4: symex_cbn; symex_auto.
  3: symex_cbn; symex_auto.
  2: symex_cbn; symex_auto.
  1: symex_cbn; symex_auto.
  12: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
  11: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
  10: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
  9: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
  8: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
  7: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
  6: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
  5: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
  4: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
  3: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
  2: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
  1: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
  fwa_unhide. hw_regs.
Qed.

Lemma hw_fin1A : forall regs m s init curr,
  RI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + -288) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5952) / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5952) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw init -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw curr ->
  0 <= init <= 258 -> 0 <= curr <= 65536 ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x9ac)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x9b8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (curr + init) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + -288) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5952)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aC.fwk = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAM HD2 HF HFW HLFimg HSHW PV2.
  intros regs m s init curr HRI H2 H23 H19 H8 H9 Hi Hc. open_fw.
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  open_ri HRI. clear HROM. fwa_hide.
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCA 10%nat [false] [RVal (ELit 0)]
      [(2, EAdd (EVar 33) (ELit (-288))); (23, EAdd (EShr (EAdd (EVar 32) (ELit 5952)) 3) (ELit 2147450880));
       (19, EAdd (EVar 32) (ELit 5952)); (8, EVar 34); (9, EVar 35)]
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 259); (35%nat, 65537)] NoRegions
      [S; sp; init; curr] NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.
  6: fo_acc_pre.
  6: try symexF_acc.
  5: fo_sok_pre.
  6: fo_sok_one.
  5: fo_sok_one.
  4: fo_fb. 3: fo_vb. 2: fo_pins.
  1: fo_sc_pre.
  2: symex_cbn; symex_auto.
  1: symex_cbn; symex_auto.
  6: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | intros; unfold F0; lia] end.
  5: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | intros; unfold F0; lia] end.
  4: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | intros; unfold F0; lia] end.
  3: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | intros; unfold F0; lia] end.
  2: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | intros; unfold F0; lia] end.
  1: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | intros; unfold F0; lia] end.
  fwa_unhide. hw_regs.
Qed.

Lemma hw_fin2A : forall regs m s init,
  RI m s -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water s < 65536 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + -288) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5952) / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5952) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw init -> 0 <= init <= 258 ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0xa14)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x9b8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water s + init) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + -288) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5952)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aC.fwk = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAM HD2 HF HFW HLFimg HSHW PV2.
  intros regs m s init HRI Hhw H2 H23 H19 H8 Hi. open_fw.
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  open_ri HRI. clear HROM.
  lazymatch goal with Hz : zst _ _ _ _ _ _ _ _ _ |- _ => cellS Hz dsl_high_water C5952; unfold cell in C5952 end.
  fwa_hide.
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCA 10%nat [false; true] [RVal (ELit 0); RVal (EVar 35)]
      [(2, EAdd (EVar 33) (ELit (-288))); (23, EAdd (EShr (EAdd (EVar 32) (ELit 5952)) 3) (ELit 2147450880));
       (19, EAdd (EVar 32) (ELit 5952)); (8, EVar 34)]
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 259); (35%nat, 65537)] NoRegions
      [S; sp; init; ds_high_water s] NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.
  6: fo_acc_pre.
  8: try symexF_acc.
  7: try symexF_acc.
  6: try symexF_acc.
  5: fo_sok_pre.
  7: fo_sok_one.
  6: fo_sok_one.
  5: fo_sok_one.
  4: fo_fb. 3: fo_vb. 2: fo_pins.
  1: fo_sc_pre.
  4: symex_cbn; symex_auto.
  3: symex_cbn; symex_auto.
  2: symex_cbn; symex_auto.
  1: symex_cbn; symex_auto.
  6: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | intros; unfold F0; lia] end.
  5: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | intros; unfold F0; lia] end.
  4: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | intros; unfold F0; lia] end.
  3: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | intros; unfold F0; lia] end.
  2: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | intros; unfold F0; lia] end.
  1: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | intros; unfold F0; lia] end.
  fwa_unhide. hw_regs.
Qed.

Lemma hw_storeA : forall regs m s v,
  RI m s -> CSTL s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + -288) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5952) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v ->
  0 <= v < 2 ^ 17 ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x9b8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0xa34)) : word)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5952)) (Z_to_le_bytes 8 v)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ RI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5952)) (Z_to_le_bytes 8 v)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_high_water s v)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + -288)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aC.fwk = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAM HD2 HF HFW HLFimg HSHW PV2 ROM_local.
  intros regs m s v HRI HK H2 H19 H8 Hv. open_fw.
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  open_ri HRI. clear HROM. fwa_hide.
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCA 6%nat NoDirs NoReads
      [(2, EAdd (EVar 33) (ELit (-288))); (19, EAdd (EVar 32) (ELit 5952)); (8, EVar 34)]
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 17)] NoRegions
      [S; sp; v] NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.
  6: fo_acc_pre.
  6: try symexF_acc.
  5: fo_sok_pre.
  7: fo_sok_one.
  6: fo_sok_one.
  5: fo_sok_one.
  4: fo_fb. 3: fo_vb. 2: fo_pins.
  1: fo_sc_pre.
  5: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | intros; unfold F0; lia] end.
  4: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | intros; unfold F0; lia] end.
  3: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | intros; unfold F0; lia] end.
  2: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | intros; unfold F0; lia] end.
  1: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | intros; unfold F0; lia] end.
  fwa_unhide.
  lazymatch goal with Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [apply RI_high_water; [exact HRI | exact HK] |]; split; [regkeep Hfr; exact H2 | fr_weak Hfr]
  end.
Qed.

Lemma hw_runA : forall regs m s,
  RI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> CSTL s -> LREGSP regs ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x914)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0xa34)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ RI m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window_high s) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + -288)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aC.fwk = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using AMEMSET HAM HD2 HF HFW HLFimg HSHW HUB HUBT PV2 ROM_local.
  intros regs m s HRI HW HK HLP. pose proof HLP as [HL _]. open_fw. open_wf HW.
  unfold fill_window_high, WIN_INIT, MAX_MATCH.
  destruct (Z.ltb_spec (ds_high_water s) (ds_window_size s)) as [Hlt|Hge].
  2: { destruct (hw_doneA regs m s HRI HW HK HL Hge) as (R & Hms & A2 & Hfr).
       exists R, m. split; [exact Hms|]. split; [exact HRI|]. split; [exact A2 | exact Hfr]. }
  cbv zeta.
  destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s)) as [C1|C1].
  - destruct (hw_call1A regs m s HRI HW HK HL Hlt C1) as (R1 & Hms1 & A1 & A2 & A10 & A11 & A12 & A8 & A9 & A23 & A19 & Hfr1).
    set (init := if 258 <? ds_window_size s - (ds_strstart s + ds_lookahead s) then 258
                 else ds_window_size s - (ds_strstart s + ds_lookahead s)) in *.
    assert (Hi : 0 <= init <= 258 /\ ds_strstart s + ds_lookahead s + init <= 2 * ws).
    { subst init. destruct (Z.ltb_spec 258 (ds_window_size s - (ds_strstart s + ds_lookahead s))); lia. }
    rewrite (wrap32_id init) by lia.
    destruct (hw_memsetA R1 m s (ds_strstart s + ds_lookahead s) init (addr! (AddrAU.f_fill_window + 0x9ac))
                HRI HW HK A1 A2 A10 A11 A12 ltac:(lia) ltac:(reflexivity) ltac:(lia) ltac:(lia) ltac:(lia))
      as (R2 & m2 & Hms2 & HRI2 & HK2 & Hfr2).
    symex_pc_lit_in Hms2.
    destruct (hw_fin1A R2 m2 _ init (ds_strstart s + ds_lookahead s) HRI2
                ltac:(rewrite (Hfr2 2%bv eq_refl); exact A2) ltac:(rewrite (Hfr2 23%bv eq_refl); exact A23)
                ltac:(rewrite (Hfr2 19%bv eq_refl); exact A19) ltac:(rewrite (Hfr2 8%bv eq_refl); exact A8)
                ltac:(rewrite (Hfr2 9%bv eq_refl); exact A9) ltac:(lia) ltac:(lia))
      as (R3 & Hms3 & B8 & B2 & B19 & Hfr3).
    destruct (hw_storeA R3 m2 _ (ds_strstart s + ds_lookahead s + init) HRI2 HK2 B2 B19 B8 ltac:(lia))
      as (R4 & Hms4 & HRI4 & C2 & Hfr4).
    eexists R4, _. split.
    { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
      eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
    split; [exact HRI4|]. split; [exact C2 | FillWinF6aC.fw_chain].
  - destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s + 258)) as [C2|C2].
    + destruct (hw_call2A regs m s HRI HW HK HL Hlt C1 C2) as (R1 & Hms1 & A1 & A2 & A10 & A11 & A12 & A8 & A23 & A19 & Hfr1).
      set (init := if ds_window_size s - ds_high_water s <? ds_strstart s + ds_lookahead s + 258 - ds_high_water s
                   then ds_window_size s - ds_high_water s
                   else ds_strstart s + ds_lookahead s + 258 - ds_high_water s) in *.
      assert (Hi : 0 <= init <= 258 /\ ds_high_water s + init <= 2 * ws).
      { subst init.
        destruct (Z.ltb_spec (ds_window_size s - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s));
          lia. }
      rewrite (wrap32_id init) by lia.
      destruct (hw_memsetA R1 m s (ds_high_water s) init (addr! (AddrAU.f_fill_window + 0xa14))
                  HRI HW HK A1 A2 A10 A11 A12 ltac:(lia) ltac:(reflexivity) ltac:(lia) ltac:(lia) ltac:(lia))
        as (R2 & m2 & Hms2 & HRI2 & HK2 & Hfr2).
      symex_pc_lit_in Hms2.
      destruct (hw_fin2A R2 m2 _ init HRI2 ltac:(dsred; lia)
                  ltac:(rewrite (Hfr2 2%bv eq_refl); exact A2) ltac:(rewrite (Hfr2 23%bv eq_refl); exact A23)
                  ltac:(rewrite (Hfr2 19%bv eq_refl); exact A19) ltac:(rewrite (Hfr2 8%bv eq_refl); exact A8)
                  ltac:(lia))
        as (R3 & Hms3 & B8 & B2 & B19 & Hfr3).
      destruct (hw_storeA R3 m2 _ (ds_high_water s + init) HRI2 HK2 B2 B19 B8 ltac:(lia))
        as (R4 & Hms4 & HRI4 & D2 & Hfr4).
      eexists R4, _. split.
      { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
        eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
      split; [exact HRI4|]. split; [exact D2 | FillWinF6aC.fw_chain].
    + destruct (hw_skipA regs m s HRI HW HK HL Hlt ltac:(lia)) as (R & Hms & A2 & Hfr).
      exists R, m. split; [exact Hms|]. split; [exact HRI|]. split; [exact A2 | exact Hfr].
Qed.

Definition fwCE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat] [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x14c))] [].

Definition restoredA : list reg := [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv.

Lemma epiA : forall regs m s,
  RI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + -288) ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0xa34)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ra
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 8 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 9 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 18 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 19
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 20 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 21 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 22 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 23
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 24 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 25 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 26 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 27
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r restoredA = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAM HD2 HF HFW Hret PV2.
  intros regs m s HRI H2. open_fw.
  pose proof HRI as (_ & HFs & _ & MF & _). unfold FillWin6aA.FWSA, FillWin6aA.fs_list in HFs.
  cbn [FillWin6aA.slots] in HFs. open_slots HFs. unfold mapped, FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK in MF. clear HRI HROM.
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  pose proof (u64_range ra) as U1. pose proof (u64_range (getr regs0 8)) as U8.
  pose proof (u64_range (getr regs0 9)) as U9. pose proof (u64_range (getr regs0 18)) as U18.
  pose proof (u64_range (getr regs0 19)) as U19. pose proof (u64_range (getr regs0 20)) as U20.
  pose proof (u64_range (getr regs0 21)) as U21. pose proof (u64_range (getr regs0 22)) as U22.
  pose proof (u64_range (getr regs0 23)) as U23. pose proof (u64_range (getr regs0 24)) as U24.
  pose proof (u64_range (getr regs0 25)) as U25. pose proof (u64_range (getr regs0 26)) as U26.
  pose proof (u64_range (getr regs0 27)) as U27.
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCE 20%nat NoDirs
      [RVal (EVar 33); RVal (EVar 34); RVal (EVar 35); RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39);
       RVal (EVar 40); RVal (EVar 41); RVal (EVar 42); RVal (EVar 43); RVal (EVar 44); RVal (EVar 45)]
      [(2, EAdd (EVar 32) (ELit (-288)))]
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 64); (34%nat, 2 ^ 64); (35%nat, 2 ^ 64); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64);
       (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64); (42%nat, 2 ^ 64); (43%nat, 2 ^ 64);
       (44%nat, 2 ^ 64); (45%nat, 2 ^ 64)] NoRegions
      [sp; bv_unsigned ra; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9); bv_unsigned (getr regs0 18);
       bv_unsigned (getr regs0 19); bv_unsigned (getr regs0 20); bv_unsigned (getr regs0 21);
       bv_unsigned (getr regs0 22); bv_unsigned (getr regs0 23); bv_unsigned (getr regs0 24);
       bv_unsigned (getr regs0 25); bv_unsigned (getr regs0 26); bv_unsigned (getr regs0 27)] NoVals F0 F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.
  6: fo_acc_pre.
  18: try symexF_acc.
  17: try symexF_acc.
  16: try symexF_acc.
  15: try symexF_acc.
  14: try symexF_acc.
  13: try symexF_acc.
  12: try symexF_acc.
  11: try symexF_acc.
  10: try symexF_acc.
  9: try symexF_acc.
  8: try symexF_acc.
  7: try symexF_acc.
  6: try symexF_acc.
  5: fo_sok_pre.
  6: fo_sok_one.
  5: fo_sok_one.
  4: fo_fb. 3: fo_vb. 2: fo_pins.
  1: fo_sc_pre.
  14: symex_cbn; symex_auto.
  13: symex_cbn; symex_auto.
  12: symex_cbn; symex_auto.
  11: symex_cbn; symex_auto.
  10: symex_cbn; symex_auto.
  9: symex_cbn; symex_auto.
  8: symex_cbn; symex_auto.
  7: symex_cbn; symex_auto.
  6: symex_cbn; symex_auto.
  5: symex_cbn; symex_auto.
  4: symex_cbn; symex_auto.
  3: symex_cbn; symex_auto.
  2: symex_cbn; symex_auto.
  1: symex_cbn; symex_auto.
  1: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | intros; unfold F0; lia] end.
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [let A := fresh "A" in symex_reg HR (2%bv : reg) as A; rewrite A; f_equal; lia|];
    repeat match goal with
           | |- _ /\ _ => split; [let A := fresh "A" in lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as A end;
                                  exact A|]
           end;
    fr_weak Hfr
  end.
Qed.

End Walk.
End FXG.
