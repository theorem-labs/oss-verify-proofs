(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem TreeMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.D6U Require FillWin6uA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.D6U Require SetDict6uB.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import FillWin6aA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import FillWinF6aK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require SetDict6aA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).    
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac symex_read_hook ::= sh_rd.
Local Ltac symexF_acc_hook0 ::= fwf_hook.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.



Definition sdCA : cfg :=
  CFG [(0%nat, 256); (1%nat, 65536); (2%nat, 65536); (3%nat, 256)] [] [EVar 1%nat]
      [(addr! (AddrAUS.f_deflateSetDictionary + 0x438)); (addr! (AddrAUS.f_deflateSetDictionary + 0x500));
       (addr! (AddrAUS.f_deflateSetDictionary + 0x554)); (addr! (AddrAUS.f_deflateSetDictionary + 0x6d0));
       (addr! (AddrAUS.f_deflateSetDictionary + 0x6f8)); (addr! (AddrAUS.f_deflateSetDictionary + 0x780));
       (addr! (AddrAUS.f_deflateSetDictionary + 0x788)); AddrAUS.f_fill_window] [].





Definition SREGS (S sp : Z) (R : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 22 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 23 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 128) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 140)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 120) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 112) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 88)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ((S + 128) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ((S + 140) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ((S + 120) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 8 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ((S + 112) / 2 ^ 3 + 2147450880).

 
Definition SPA : list (Z * expr) :=
  [(2, EVar 33); (22, ELit 2147450880); (23, EAdd (EVar 32) (ELit 128)); (26, EAdd (EVar 32) (ELit 140));
   (27, EAdd (EVar 32) (ELit 120)); (19, EAdd (EVar 32) (ELit 112)); (21, EAdd (EVar 32) (ELit 88));
   (25, EAdd (EShr (EAdd (EVar 32) (ELit 128)) 3) (ELit 2147450880));
   (20, EAdd (EShr (EAdd (EVar 32) (ELit 140)) 3) (ELit 2147450880));
   (24, EAdd (EShr (EAdd (EVar 32) (ELit 120)) 3) (ELit 2147450880));
   (8, EAdd (EShr (EAdd (EVar 32) (ELit 112)) 3) (ELit 2147450880))].

Lemma SREGS_via : forall S sp regs R (l : list reg),
  SREGS S sp regs -> (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r l = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r) ->
  forallb (fun r : reg => negb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r l)) [2; 22; 23; 26; 27; 19; 21; 25; 20; 24; 8]%bv = true ->
  SREGS S sp R.
Proof using .    
  intros S sp regs R l (A2 & A22 & A23 & A26 & A27 & A19 & A21 & A25 & A20 & A24 & A8) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X2 & X22 & X23 & X26 & X27 & X19 & X21 & X25 & X20 & X24 & X8 & _).
  unfold SREGS. rewrite !Hfr by assumption. repeat split; assumption.
Qed.

 
Definition is_clobA : list reg := [5; 6; 7; 10; 11; 13; 15; 17; 28; 29]%bv.

Section SDB.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state).
Variable ROM : (word -> option byte) -> Prop.
Variable RNG : footprint.
Hypothesis HFW : fw_pre s6a_segs AddrAUS.d_static_l_desc AddrAUS.d_static_d_desc AddrAUS.d_static_bl_desc FW_STK mem S sp p zp ds.
Hypothesis HF : FWF RNG S sp p zp ds.
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis ROM_local : rom_local6a ROM.
Hypothesis HUB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.D6U.FillWin6uA.ub_pre S p zp.
Hypothesis HSHW : SHW S p zp ds sp mem.
Hypothesis HAM : FWAM S p zp ds sp.

Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation LFW := (FillWin6aA.LF S sp p ds).
Hypothesis HLFimg : forall x, in_franges LFW x -> IMG6A_LO <= x < IMG6A_HI -> False.
Hypothesis HFRimg : forall x, sp <= x < sp + 184 -> IMG6A_LO <= x < IMG6A_HI -> False.
Local Abbreviation SRI := (SetDict6aA.SRI mem S sp p zp ds ROM).
Local Abbreviation SC := (SetDict6aA.SC ds).
Local Abbreviation IINV := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.D6U.SetDict6uB.IINV ds).
Local Abbreviation SHW_SRI := (SetDict6aA.SHW_SRI mem S sp p zp ds ROM HFW HSHW HAM HLFimg HFRimg).
Local Abbreviation SRI_ins_h := (SetDict6aA.SRI_ins_h mem S sp p zp ds ROM HFW HD2 PV2 ROM_local HLFimg HFRimg).
Local Abbreviation SRI_updPV := (SetDict6aA.SRI_updPV mem S sp p zp ds ROM HFW HD2 ROM_local HLFimg HFRimg).
Local Abbreviation SRI_updHD := (SetDict6aA.SRI_updHD mem S sp p zp ds ROM HFW PV2 ROM_local HLFimg HFRimg).

 
Local Ltac open_fw := open_fwpre HFW;
  unfold FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ReadBufK6a.RB_STK6A,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ReadBufK6a.RB_FR6A, AM_STK in *.
Local Ltac apart i j := apart_of HFW i j.



Definition IREGSA (R : bvmap 5 word) (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state) (str n : Z) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 13 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw str /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_hash_shift s) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 14 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw W
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 16 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.lxor W (-1)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_ins_h s).



Definition IPA : list (Z * expr) :=
  [(15, EVar 42); (13, EVar 41); (12, EVar 44); (14, EVar 34); (16, EXor (EVar 34) (ELit (-1))); (17, EVar 43)].



Definition ISR : list (option expr) :=
  [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0%nat (EAdd (EVar 41) (ELit 2))); RVal (ELit 0); RVal (EVar 45);
   RVal (ELit 0); RVal (EVar 36); RVal (ELit 0); RVal (ELit 0); RVal (EVar 47); RVal (ELit 0); RVal (EVar 35);
   RVal (EVar 46); RVal (ELit 0)].

Local Ltac run_is s str n X dirs :=
  let pins := eval vm_compute in (SPA ++ IPA) in
  let rdv := eval vm_compute in ISR in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF s6a_segs sdCA 80%nat dirs rdv pins
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 65537); (42%nat, 65537); (43%nat, 65536);
       (44%nat, 32); (45%nat, 65536); (46%nat, 32768); (47%nat, 65536)] NoRegions
      [S; sp; W; PV; HD; strm; INP; ws; hs; str; n; ds_ins_h s; ds_hash_shift s; ds_hash_mask s; ds_w_mask s;
       pb (ds_head s) X] NoVals
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | _ => fwf_clear end
  end.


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
Local Ltac ob_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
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
Local Ltac ob_rg :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_acc :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac run_is_tail := lazymatch goal with |- acc_in _ _ => idtac | _ => fwf_clear end.
Local Ltac acc_open := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn.
Local Ltac run_is_open s str n X dirs :=
  let pins := eval vm_compute in (SPA ++ IPA) in
  let rdv := eval vm_compute in ISR in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs sdCA 80%nat dirs rdv pins
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 65537); (42%nat, 65537); (43%nat, 65536);
       (44%nat, 32); (45%nat, 65536); (46%nat, 32768); (47%nat, 65536)] NoRegions
      [S; sp; W; PV; HD; strm; INP; ws; hs; str; n; ds_ins_h s; ds_hash_shift s; ds_hash_mask s; ds_w_mask s;
       pb (ds_head s) X] NoVals
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.

 
Local Ltac cells_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?f ?i =>
      match goal with
      | Hc : cells sg m ?P ?st ?w ?N f |- _ =>
          eapply (cell_read_at sg m a w (f i));
          [ replace a with (P + st * i) by (rewrite ?szwrap32_small by lia; lia); apply Hc; lia
          | symmetry; apply Z.mod_small; cbn -[wb pb]; first [apply wb_range | apply pb_range] ]
      end
  end.

 
Local Ltac div_lia :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  repeat match goal with H : hidden ((0 <= _ /\ _ <= 2147450880) \/ _) |- _ => unfold hidden in H end;
  first [ solve [LiaFastL.prune_arith_ctx; Z.div_mod_to_equations; lia] | (Z.div_mod_to_equations; lia) ].

 
Local Ltac is_close :=
  lazymatch goal with
  | |- acc_in _ _ => symexF_acc
  | _ =>
  cbn [fam] in *; change (2 ^ 1) with 2 in *;
  first [ assumption | fam_bounds | sh_rd | symex_read_auto | symex_sok_auto | symex_store_auto | zcond_close | cells_rd
        | rewrite ?Z.mod_small by lia; first [cells_rd | sh_rd]
        | rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | lazymatch goal with
          | |- _ \/ _ =>
              lazymatch goal with
              | |- context [_ / 2 ^ 3] => fail
              | |- _ => match goal with H : hidden ?P |- _ =>
                          lazymatch P with context [HD] => lazymatch P with context [S] =>
                            solve [pose proof (H : P); lia] end end end
              end
          end
        | div_lia
        | fwa_unhide; lia ]
  end.

 
Local Ltac hlia := first [ lia | match goal with H : hidden ?P |- _ => solve [pose proof (H : P); lia] end ].



Local Ltac side_only tac := lazymatch goal with _ : regs_ok _ _ _ |- _ => idtac | |- _ => tac end.
Local Ltac ubs_close :=
  side_only ltac:(repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end;
                  first [ lia | cbn; lia | rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia
                        | Z.div_mod_to_equations; lia ]).

Local Ltac regkeep Hfr := lazymatch goal with |- getr _ ?r = _ => rewrite (Hfr r eq_refl) end.



Local Ltac is_fin s str n X Y s1 s2 s3 :=
  lazymatch goal with
  | HRI : SetDict6aA.SRI _ _ _ _ _ _ _ ?m s, HK : SetDict6aA.SC _ s,
    Hprev : cells _ ?m _ 2 2 _ (arr_get (ds_prev s)), Hhd : cells _ ?m _ 2 2 _ (arr_get (ds_head s)),
    Hhb : forall i, _ -> 0 <= arr_get (ds_head s) i < 65536, Hpb : forall i, _ -> 0 <= arr_get (ds_prev s) i < 65536,
    Kpl : arr_len (ds_prev s) = _, Khl : arr_len (ds_head s) = _,
    HR : regs_ok _ _ ?R, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    eexists R, _; split; [exact Hms|];
    rewrite (Z_to_le_bytes_eqm 2 (pb (ds_head s) X) (arr_get (ds_head s) X))
      by (unfold pb; change (2 ^ (8 * Z.of_nat 2)) with 65536; rewrite !Z.mod_mod by lia; reflexivity);
    rewrite (Z_to_le_bytes_eqm 2 str (wrap16 str))
      by (rewrite wrap16_mod; change (2 ^ (8 * Z.of_nat 2)) with (2 ^ 16); rewrite Z.mod_mod by lia; reflexivity);
    let HRI1 := fresh "HRI1" in let HK1 := fresh "HK1" in
    pose proof (SRI_ins_h m s X HRI HK) as HRI1; fold s1 in HRI1;
    pose proof (FillWin6aA.CSTL_ins_h ds s X HK) as HK1; fold s1 in HK1;
    let Hp1 := fresh "Hp1" in
    assert (Hp1 : cells s6a_segs (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) PV 2 2 ws (arr_get (ds_prev s)))
      by (apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; hlia); exact Hprev);
    let Hp2 := fresh "Hp2" in
    pose proof (cells_write_cell s6a_segs _ PV 2 2 ws (arr_get (ds_prev s)) Y (arr_get (ds_head s) X) Hp1
                  ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hp2;
    replace (PV + 2 * Y) with (PV + Y * 2 ^ 1) in Hp2 by lia;
    let HRI2 := fresh "HRI2" in let HK2 := fresh "HK2" in
    assert (HRI2 : SRI (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1))
                          (Z_to_le_bytes 2 (arr_get (ds_head s) X))) s2);
    [ eapply (SRI_updPV _ _ s1 _ HRI1 HK1);
      [ apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl | apply sub_franges_here; cbn; lia]
      | intros x Hx; apply wbytes_grows; exact Hx
      | rewrite arr_len_set; subst s1; dsred; exact Kpl
      | refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hp2); intros i Hi; cbn beta; subst s1; dsred;
        subst Y; rewrite arr_get_set; unfold arr_inb; rewrite Kpl;
        destruct (Z.eqb_spec (Z.land str (ds_w_mask s)) i), (Z.eqb_spec i (Z.land str (ds_w_mask s))),
                 (Z.leb_spec 0 (Z.land str (ds_w_mask s))), (Z.ltb_spec (Z.land str (ds_w_mask s)) ws);
          cbn [andb]; try reflexivity; lia ]
    | assert (HK2 : FillWin6aA.CSTL ds s2)
        by (apply FillWin6aA.CSTL_set_prev; [exact HK1 | rewrite arr_len_set; subst s1; dsred; exact Kpl]);
      let Hh2 := fresh "Hh2" in
      assert (Hh2 : cells s6a_segs (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1))
                                     (Z_to_le_bytes 2 (arr_get (ds_head s) X))) HD 2 2 hs (arr_get (ds_head s)));
      [ apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; hlia);
        apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; hlia); exact Hhd
      | let Hh3 := fresh "Hh3" in
        pose proof (cells_write_cell s6a_segs _ HD 2 2 hs (arr_get (ds_head s)) X (wrap16 str) Hh2
                      ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hh3;
        replace (HD + 2 * X) with (HD + X * 2 ^ 1) in Hh3 by lia;
        let HRI3 := fresh "HRI3" in
        assert (HRI3 : SRI (wbytes (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1))
                                     (Z_to_le_bytes 2 (arr_get (ds_head s) X)))
                             (zw (HD + X * 2 ^ 1)) (Z_to_le_bytes 2 (wrap16 str))) s3);
        [ eapply (SRI_updHD _ _ s2 _ HRI2 HK2);
          [ apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl | apply sub_franges_here; cbn; lia]
          | intros x Hx; apply wbytes_grows; exact Hx
          | rewrite arr_len_set; subst s2 s1; dsred; exact Khl
          | refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hh3); intros i Hi; cbn beta; subst s2 s1; dsred;
            rewrite arr_get_set; unfold arr_inb; rewrite Khl;
            destruct (Z.eqb_spec X i), (Z.eqb_spec i X), (Z.leb_spec 0 X), (Z.ltb_spec X hs);
              cbn [andb]; try reflexivity; lia ]
        | split; [exact HRI3|];
          split; [unfold SetDict6aA.SC; apply FillWin6aA.CSTL_set_head; [exact HK2 | rewrite arr_len_set; subst s2 s1; dsred; exact Khl]|];
          split; [eapply SREGS_via; [eassumption | exact Hfr | reflexivity]|];
          split;
          [ unfold IREGSA; subst s3 s2 s1; dsred;
            repeat match goal with |- _ /\ _ => split end;
            first [ regkeep Hfr; assumption
                  | let Ax := fresh "Ax" in lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as Ax end;
                    rewrite Ax; rewrite ?szwrap32_small by lia; first [reflexivity | f_equal; lia] ]
          | split;
            [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.D6U.SetDict6uB.IINV; subst s3 s2 s1; dsred;
              repeat match goal with |- _ /\ _ => split end; try lia;
              first
                [ assumption
                | let i := fresh "i" in let Hi := fresh "Hi" in
                  intros i Hi; rewrite arr_get_set;
                  destruct (_ && _);
                  [ first [ apply Hhb; lia | pose proof (wrap16_range str); lia ]
                  | first [ apply Hpb; exact Hi | apply Hhb; exact Hi ] ] ]
            | split; [fr_weak Hfr|];
              repeat (apply agree_out_wbytes; [| rewrite ?length_Z_to_le_bytes; cbn; lia
                                                 | rewrite ?length_Z_to_le_bytes; cbn; lia
                                                 | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat];
                                                   repeat first [apply sub_franges_here; lia | apply sub_franges_later]]);
              apply agree_out_refl ] ] ] ] ]
  end.

 
Local Ltac is_post s str n :=
  set (F := fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) in *;
  set (X := Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s)) (F 0%nat (str + 2))) (ds_hash_mask s)) in *;
  set (Y := Z.land str (ds_w_mask s)) in *;
  lazymatch goal with Hwb : forall i, _ -> 0 <= arr_get (ds_window s) i < 256, Kwl : arr_len (ds_window s) = _ |- _ =>
    let EX := fresh "EX" in
    assert (EX : X = update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 2)));
    [ subst X F; cbn [fam];
      rewrite (wb_get (ds_window s) ltac:(intros j Hj; apply Hwb; rewrite <- Kwl; exact Hj)) by (rewrite Kwl; lia);
      apply update_hash_sllw; try reflexivity; lia
    | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.D6U.SetDict6uB.sd_next; change (str + (MIN_MATCH - 1)) with (str + 2); rewrite <- EX;
      set (s1 := set_ins_h s X);
      set (s2 := set_prev s1 (arr_set (ds_prev s1) (Z.land str (ds_w_mask s1)) (arr_get (ds_head s1) X)));
      set (s3 := set_head s2 (arr_set (ds_head s2) X (wrap16 str)));
      is_fin s str n X Y s1 s2 s3 ]
  end.

 


Lemma is_stepA_eq1 : forall regs m s str n,
  SRI m s -> SC s -> SREGS S sp regs -> IREGSA regs s str n -> IINV s str n -> 1 <= n -> n = 1 ->
  let s3 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.D6U.SetDict6uB.sd_next s str in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAUS.f_deflateSetDictionary + 0x554)) : word) m s6a_rom)
                 (mkst R (if n =? 1 then ((waddr! (AddrAUS.f_deflateSetDictionary + 0x6d0)) : word)
                          else ((waddr! (AddrAUS.f_deflateSetDictionary + 0x554)) : word)) m' s6a_rom)
    /\ SRI m' s3 /\ SC s3 /\ SREGS S sp R /\ IREGSA R s3 (str + 1) (n - 1) /\ IINV s3 (str + 1) (n - 1)
    /\ (forall r : reg, reg_in r is_clobA = false -> getr R r = getr regs r)
    /\ agree_out [(S + 128, 4); (PV, 2 * ws); (HD, 2 * hs)] m m'.
Proof using HAM HD2 HF HFRimg HFW HLFimg HSHW HUB PV2 ROM_local.    
  intros regs m s str n HRI HK HSR HIR HIV Hn N1 s3. open_fw. OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.D6U.FillWin6uA.open_ub HUB.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  pose proof HSR as (P2 & P22 & P23 & P26 & P27 & P19 & P21 & P25 & P20 & P24 & P8).
  pose proof HIR as (I15 & I13 & I12 & I14 & I16 & I17).
  pose proof HIV as (Vsh & Vhm & Vwm & Vstr & Vsl & Vih & Hwb & Hpb & Hhb).
  pose proof HRI as (Hz & Hag & Hgr & Hrom).
   
  cellS Hz dsl_head C120. cellS Hz dsl_w_mask C88. cellS Hz dsl_prev C112. cellS Hz dsl_hash_mask C140.
  unfold cell in C120, C88, C112, C140.
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  pose proof (fp_mapS _ _ _ _ _ _ _ _ _ _ _ HFW) as MS0. pose proof (fp_mapW _ _ _ _ _ _ _ _ _ _ _ HFW) as MW0.
  pose proof (fp_mapP _ _ _ _ _ _ _ _ _ _ _ HFW) as MP0. pose proof (fp_mapH _ _ _ _ _ _ _ _ _ _ _ HFW) as MH0.
  assert (MS : mapped m S dsl_SIZE) by (intros x Hx; apply Hgr, MS0, Hx).
  assert (MW : mapped m W (2 * ws)) by (intros x Hx; apply Hgr, MW0, Hx).
  assert (MP : mapped m PV (2 * ws)) by (intros x Hx; apply Hgr, MP0, Hx).
  assert (MH : mapped m HD (2 * hs)) by (intros x Hx; apply Hgr, MH0, Hx).
  clear MS0 MW0 MP0 MH0.
  unfold mapped, dsl_SIZE in MS, MW, MP, MH.
  pose proof (SHW_SRI m s HRI) as SH.
  destruct SH as (RTC & TB & SSS & SSW & SSP & SSH & SSZ & _). unfold dsl_SIZE, zsl_SIZE in SSS, SSZ.
  clear RTC TB SSZ.
  pose proof HAM as (AMS & AMW & AMP & AMH & AMZ & _).
  unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE, zsl_SIZE in AMS, AMW, AMP, AMH, AMZ. clear AMZ.
  pose proof Hz as (_ & Hwin & Hprev & Hhead & _).
  unfold dsl_windowA in Hwin. rewrite Kwl in Hwin. unfold dsl_prevA in Hprev. rewrite Kpl in Hprev.
  unfold dsl_headA in Hhead. rewrite Khl in Hhead.
  assert (Hcw : cells s6a_segs m W 1 1 (2 * ws) (wb (ds_window s))).
  { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hwin). intros i Hi. symmetry. apply wb_get; [|rewrite Kwl; exact Hi].
    intros j Hj. apply Hwb. rewrite <- Kwl. exact Hj. }
  assert (Hch : cells s6a_segs m HD 2 2 hs (pb (ds_head s))).
  { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hhead). intros i Hi. symmetry. apply pb_get; [|rewrite Khl; exact Hi].
    intros j Hj. apply Hhb. rewrite <- Khl. exact Hj. }
  clear Hwin.
   
  pose proof (land_mask_range (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s))
                (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s)) 0%nat (str + 2)))
                (ds_hash_mask s) ltac:(lia)) as HXr.
  pose proof (pb_range (ds_head s) (Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s))
                (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s)) 0%nat (str + 2)))
                (ds_hash_mask s))) as HhX.
  assert (HY : 0 <= Z.land str (ds_w_mask s) <= ws - 1) by (rewrite Vwm; apply land_mask_range; lia).
  apart 0%nat 1%nat. apart 0%nat 3%nat. apart 0%nat 4%nat.
  apart 1%nat 3%nat. apart 1%nat 4%nat. apart 3%nat 4%nat.
  fwa_hide.
  clear Hag Hrom.
  subst s3.
  replace (n =? 1) with true by (symmetry; apply Z.eqb_eq; exact N1).
  run_is_open s str n (Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s))
              (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s)) 0%nat (str + 2)))
              (ds_hash_mask s))
    [false; false; false; false; false; false; false; false; false; false; false; false; false; false; false;
     false; false; false; false; false].
  

  6: acc_open. 23: (try symexF_acc; run_is_tail). 22: (try symexF_acc; run_is_tail). 21: (try symexF_acc; run_is_tail).
  20: (try symexF_acc; run_is_tail). 19: (try symexF_acc; run_is_tail). 18: (try symexF_acc; run_is_tail).
  17: (try symexF_acc; run_is_tail). 16: (try symexF_acc; run_is_tail). 15: (try symexF_acc; run_is_tail).
  14: (try symexF_acc; run_is_tail). 13: (try symexF_acc; run_is_tail). 12: (try symexF_acc; run_is_tail).
  11: (try symexF_acc; run_is_tail). 10: (try symexF_acc; run_is_tail). 9: (try symexF_acc; run_is_tail).
  8: (try symexF_acc; run_is_tail). 7: (try symexF_acc; run_is_tail). 6: (try symexF_acc; run_is_tail).
  5: (cbn [rg_goals];
      repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
      unfold rg_goal; cbn [fst snd]; symex_cbn;
      repeat match goal with
             | |- context [Z.to_nat ?e] =>
                 let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
             end).
  12-19: (try (split; [lia|]); try (split; [lia|]); symex_auto; run_is_tail).
  5-11: (try (split; [lia|]); try (split; [lia|]); symex_auto; run_is_tail).
  4: (ob_fb; run_is_tail). 3: (ob_vb; run_is_tail). 2: (ob_pins; run_is_tail).
  1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
  29-41: (symex_cbn; symex_auto; run_is_tail). 15-28: (symex_cbn; symex_auto; run_is_tail).
  1-14: (symex_cbn; symex_auto; run_is_tail).
  all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => run_is_tail end).
  28: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  27: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  26: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  25: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  24: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  23: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  22: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  21: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  20: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  19: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  18: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  17: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  16: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  15: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  14: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  13: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  12: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  11: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  10: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  9: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  8: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  7: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  6: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  5: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  4: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  3: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  2: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  1: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  all: try solve [ubs_close].
   
  set (F := fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) in *.
  set (X := Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s)) (F 0%nat (str + 2))) (ds_hash_mask s)) in *.
  set (Y := Z.land str (ds_w_mask s)) in *.
  assert (EX : X = update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 2))).
  { subst X F; cbn [fam];
    rewrite (wb_get (ds_window s) ltac:(intros j Hj; apply Hwb; rewrite <- Kwl; exact Hj)) by (rewrite Kwl; lia);
    apply update_hash_sllw; try reflexivity; lia. }
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.D6U.SetDict6uB.sd_next; change (str + (MIN_MATCH - 1)) with (str + 2); rewrite <- EX.
  set (s1 := set_ins_h s X).
  set (s2 := set_prev s1 (arr_set (ds_prev s1) (Z.land str (ds_w_mask s1)) (arr_get (ds_head s1) X))).
  set (s3 := set_head s2 (arr_set (ds_head s2) X (wrap16 str))).
  eexists R, _; split; [exact Hms|].
  rewrite (Z_to_le_bytes_eqm 2 (pb (ds_head s) X) (arr_get (ds_head s) X))
    by (unfold pb; change (2 ^ (8 * Z.of_nat 2)) with 65536; rewrite !Z.mod_mod by lia; reflexivity).
  rewrite (Z_to_le_bytes_eqm 2 str (wrap16 str))
    by (rewrite wrap16_mod; change (2 ^ (8 * Z.of_nat 2)) with (2 ^ 16); rewrite Z.mod_mod by lia; reflexivity).
  pose proof (SRI_ins_h m s X HRI HK) as HRI1; fold s1 in HRI1.
  pose proof (FillWin6aA.CSTL_ins_h ds s X HK) as HK1; fold s1 in HK1.
  assert (Hp1 : cells s6a_segs (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) PV 2 2 ws (arr_get (ds_prev s)))
    by (apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; hlia); exact Hprev).
  pose proof (cells_write_cell s6a_segs _ PV 2 2 ws (arr_get (ds_prev s)) Y (arr_get (ds_head s) X) Hp1
                ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hp2.
  replace (PV + 2 * Y) with (PV + Y * 2 ^ 1) in Hp2 by lia.
  assert (HRI2 : SRI (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1))
                        (Z_to_le_bytes 2 (arr_get (ds_head s) X))) s2).
  { eapply (SRI_updPV _ _ s1 _ HRI1 HK1);
    [ apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl | apply sub_franges_here; cbn; lia]
    | intros x Hx; apply wbytes_grows; exact Hx
    | rewrite arr_len_set; subst s1; dsred; exact Kpl
    | refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hp2); intros i Hi; cbn beta; subst s1; dsred;
      subst Y; rewrite arr_get_set; unfold arr_inb; rewrite Kpl;
      destruct (Z.eqb_spec (Z.land str (ds_w_mask s)) i), (Z.eqb_spec i (Z.land str (ds_w_mask s))),
               (Z.leb_spec 0 (Z.land str (ds_w_mask s))), (Z.ltb_spec (Z.land str (ds_w_mask s)) ws);
        cbn [andb]; try reflexivity; lia ]. }
  assert (HK2 : FillWin6aA.CSTL ds s2)
    by (apply FillWin6aA.CSTL_set_prev; [exact HK1 | rewrite arr_len_set; subst s1; dsred; exact Kpl]).
  assert (Hh2 : cells s6a_segs (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1))
                                 (Z_to_le_bytes 2 (arr_get (ds_head s) X))) HD 2 2 hs (arr_get (ds_head s))).
  { apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; hlia);
    apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; hlia); exact Hhead. }
  pose proof (cells_write_cell s6a_segs _ HD 2 2 hs (arr_get (ds_head s)) X (wrap16 str) Hh2
                ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hh3.
  replace (HD + 2 * X) with (HD + X * 2 ^ 1) in Hh3 by lia.
  assert (HRI3 : SRI (wbytes (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1))
                               (Z_to_le_bytes 2 (arr_get (ds_head s) X)))
                       (zw (HD + X * 2 ^ 1)) (Z_to_le_bytes 2 (wrap16 str))) s3).
  { eapply (SRI_updHD _ _ s2 _ HRI2 HK2);
    [ apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl | apply sub_franges_here; cbn; lia]
    | intros x Hx; apply wbytes_grows; exact Hx
    | rewrite arr_len_set; subst s2 s1; dsred; exact Khl
    | refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hh3); intros i Hi; cbn beta; subst s2 s1; dsred;
      rewrite arr_get_set; unfold arr_inb; rewrite Khl;
      destruct (Z.eqb_spec X i), (Z.eqb_spec i X), (Z.leb_spec 0 X), (Z.ltb_spec X hs);
        cbn [andb]; try reflexivity; lia ]. }
  split; [exact HRI3|].
  split; [unfold SetDict6aA.SC; apply FillWin6aA.CSTL_set_head; [exact HK2 | rewrite arr_len_set; subst s2 s1; dsred; exact Khl]|].
  split; [eapply SREGS_via; [eassumption | exact Hfr | reflexivity]|].
  split.
  { unfold IREGSA; subst s3 s2 s1; dsred;
    repeat match goal with |- _ /\ _ => split end;
    first [ regkeep Hfr; assumption
          | let Ax := fresh "Ax" in lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as Ax end;
            rewrite Ax; rewrite ?szwrap32_small by lia; first [reflexivity | f_equal; lia] ]. }
  split.
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.D6U.SetDict6uB.IINV; subst s3 s2 s1; dsred;
    repeat match goal with |- _ /\ _ => split end; try lia;
    first
      [ assumption
      | let i := fresh "i" in let Hi := fresh "Hi" in
        intros i Hi; rewrite arr_get_set;
        destruct (_ && _);
        [ first [ apply Hhb; lia | pose proof (wrap16_range str); lia ]
        | first [ apply Hpb; exact Hi | apply Hhb; exact Hi ] ] ]. }
  split; [fr_weak Hfr|].
  repeat (apply agree_out_wbytes; [| rewrite ?length_Z_to_le_bytes; cbn; lia
                                     | rewrite ?length_Z_to_le_bytes; cbn; lia
                                     | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat];
                                       repeat first [apply sub_franges_here; lia | apply sub_franges_later]]);
  apply agree_out_refl.
Qed.

Lemma is_stepA_ne1 : forall regs m s str n,
  SRI m s -> SC s -> SREGS S sp regs -> IREGSA regs s str n -> IINV s str n -> 1 <= n -> n <> 1 ->
  let s3 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.D6U.SetDict6uB.sd_next s str in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAUS.f_deflateSetDictionary + 0x554)) : word) m s6a_rom)
                 (mkst R (if n =? 1 then ((waddr! (AddrAUS.f_deflateSetDictionary + 0x6d0)) : word)
                          else ((waddr! (AddrAUS.f_deflateSetDictionary + 0x554)) : word)) m' s6a_rom)
    /\ SRI m' s3 /\ SC s3 /\ SREGS S sp R /\ IREGSA R s3 (str + 1) (n - 1) /\ IINV s3 (str + 1) (n - 1)
    /\ (forall r : reg, reg_in r is_clobA = false -> getr R r = getr regs r)
    /\ agree_out [(S + 128, 4); (PV, 2 * ws); (HD, 2 * hs)] m m'.
Proof using HAM HD2 HF HFRimg HFW HLFimg HSHW HUB PV2 ROM_local.    
  intros regs m s str n HRI HK HSR HIR HIV Hn N1 s3. open_fw. OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.D6U.FillWin6uA.open_ub HUB.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  pose proof HSR as (P2 & P22 & P23 & P26 & P27 & P19 & P21 & P25 & P20 & P24 & P8).
  pose proof HIR as (I15 & I13 & I12 & I14 & I16 & I17).
  pose proof HIV as (Vsh & Vhm & Vwm & Vstr & Vsl & Vih & Hwb & Hpb & Hhb).
  pose proof HRI as (Hz & Hag & Hgr & Hrom).
   
  cellS Hz dsl_head C120. cellS Hz dsl_w_mask C88. cellS Hz dsl_prev C112. cellS Hz dsl_hash_mask C140.
  unfold cell in C120, C88, C112, C140.
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  pose proof (fp_mapS _ _ _ _ _ _ _ _ _ _ _ HFW) as MS0. pose proof (fp_mapW _ _ _ _ _ _ _ _ _ _ _ HFW) as MW0.
  pose proof (fp_mapP _ _ _ _ _ _ _ _ _ _ _ HFW) as MP0. pose proof (fp_mapH _ _ _ _ _ _ _ _ _ _ _ HFW) as MH0.
  assert (MS : mapped m S dsl_SIZE) by (intros x Hx; apply Hgr, MS0, Hx).
  assert (MW : mapped m W (2 * ws)) by (intros x Hx; apply Hgr, MW0, Hx).
  assert (MP : mapped m PV (2 * ws)) by (intros x Hx; apply Hgr, MP0, Hx).
  assert (MH : mapped m HD (2 * hs)) by (intros x Hx; apply Hgr, MH0, Hx).
  clear MS0 MW0 MP0 MH0.
  unfold mapped, dsl_SIZE in MS, MW, MP, MH.
  pose proof (SHW_SRI m s HRI) as SH.
  destruct SH as (RTC & TB & SSS & SSW & SSP & SSH & SSZ & _). unfold dsl_SIZE, zsl_SIZE in SSS, SSZ.
  clear RTC TB SSZ.
  pose proof HAM as (AMS & AMW & AMP & AMH & AMZ & _).
  unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE, zsl_SIZE in AMS, AMW, AMP, AMH, AMZ. clear AMZ.
  pose proof Hz as (_ & Hwin & Hprev & Hhead & _).
  unfold dsl_windowA in Hwin. rewrite Kwl in Hwin. unfold dsl_prevA in Hprev. rewrite Kpl in Hprev.
  unfold dsl_headA in Hhead. rewrite Khl in Hhead.
  assert (Hcw : cells s6a_segs m W 1 1 (2 * ws) (wb (ds_window s))).
  { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hwin). intros i Hi. symmetry. apply wb_get; [|rewrite Kwl; exact Hi].
    intros j Hj. apply Hwb. rewrite <- Kwl. exact Hj. }
  assert (Hch : cells s6a_segs m HD 2 2 hs (pb (ds_head s))).
  { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hhead). intros i Hi. symmetry. apply pb_get; [|rewrite Khl; exact Hi].
    intros j Hj. apply Hhb. rewrite <- Khl. exact Hj. }
  clear Hwin.
   
  pose proof (land_mask_range (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s))
                (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s)) 0%nat (str + 2)))
                (ds_hash_mask s) ltac:(lia)) as HXr.
  pose proof (pb_range (ds_head s) (Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s))
                (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s)) 0%nat (str + 2)))
                (ds_hash_mask s))) as HhX.
  assert (HY : 0 <= Z.land str (ds_w_mask s) <= ws - 1) by (rewrite Vwm; apply land_mask_range; lia).
  apart 0%nat 1%nat. apart 0%nat 3%nat. apart 0%nat 4%nat.
  apart 1%nat 3%nat. apart 1%nat 4%nat. apart 3%nat 4%nat.
  fwa_hide.
  clear Hag Hrom.
  subst s3.
  replace (n =? 1) with false by (symmetry; apply Z.eqb_neq; exact N1).
  run_is_open s str n (Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s))
              (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s)) 0%nat (str + 2)))
              (ds_hash_mask s))
    [false; false; false; false; false; false; false; false; false; false; false; false; false; false; false;
     false; false; false; false; true].
  

  6: acc_open. 23: (try symexF_acc; run_is_tail). 22: (try symexF_acc; run_is_tail). 21: (try symexF_acc; run_is_tail).
  20: (try symexF_acc; run_is_tail). 19: (try symexF_acc; run_is_tail). 18: (try symexF_acc; run_is_tail).
  17: (try symexF_acc; run_is_tail). 16: (try symexF_acc; run_is_tail). 15: (try symexF_acc; run_is_tail).
  14: (try symexF_acc; run_is_tail). 13: (try symexF_acc; run_is_tail). 12: (try symexF_acc; run_is_tail).
  11: (try symexF_acc; run_is_tail). 10: (try symexF_acc; run_is_tail). 9: (try symexF_acc; run_is_tail).
  8: (try symexF_acc; run_is_tail). 7: (try symexF_acc; run_is_tail). 6: (try symexF_acc; run_is_tail).
  5: (cbn [rg_goals];
      repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
      unfold rg_goal; cbn [fst snd]; symex_cbn;
      repeat match goal with
             | |- context [Z.to_nat ?e] =>
                 let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
             end).
  12-19: (try (split; [lia|]); try (split; [lia|]); symex_auto; run_is_tail).
  5-11: (try (split; [lia|]); try (split; [lia|]); symex_auto; run_is_tail).
  4: (ob_fb; run_is_tail). 3: (ob_vb; run_is_tail). 2: (ob_pins; run_is_tail).
  1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
  29-41: (symex_cbn; symex_auto; run_is_tail). 15-28: (symex_cbn; symex_auto; run_is_tail).
  1-14: (symex_cbn; symex_auto; run_is_tail).
  all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => run_is_tail end).
  28: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  27: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  26: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  25: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  24: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  23: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  22: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  21: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  20: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  19: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  18: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  17: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  16: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  15: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  14: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  13: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  12: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  11: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  10: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  9: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  8: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  7: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  6: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  5: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  4: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  3: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  2: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  1: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [is_close] end).
  all: try solve [ubs_close].
   
  set (F := fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) in *.
  set (X := Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s)) (F 0%nat (str + 2))) (ds_hash_mask s)) in *.
  set (Y := Z.land str (ds_w_mask s)) in *.
  assert (EX : X = update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 2))).
  { subst X F; cbn [fam];
    rewrite (wb_get (ds_window s) ltac:(intros j Hj; apply Hwb; rewrite <- Kwl; exact Hj)) by (rewrite Kwl; lia);
    apply update_hash_sllw; try reflexivity; lia. }
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.D6U.SetDict6uB.sd_next; change (str + (MIN_MATCH - 1)) with (str + 2); rewrite <- EX.
  set (s1 := set_ins_h s X).
  set (s2 := set_prev s1 (arr_set (ds_prev s1) (Z.land str (ds_w_mask s1)) (arr_get (ds_head s1) X))).
  set (s3 := set_head s2 (arr_set (ds_head s2) X (wrap16 str))).
  eexists R, _; split; [exact Hms|].
  rewrite (Z_to_le_bytes_eqm 2 (pb (ds_head s) X) (arr_get (ds_head s) X))
    by (unfold pb; change (2 ^ (8 * Z.of_nat 2)) with 65536; rewrite !Z.mod_mod by lia; reflexivity).
  rewrite (Z_to_le_bytes_eqm 2 str (wrap16 str))
    by (rewrite wrap16_mod; change (2 ^ (8 * Z.of_nat 2)) with (2 ^ 16); rewrite Z.mod_mod by lia; reflexivity).
  pose proof (SRI_ins_h m s X HRI HK) as HRI1; fold s1 in HRI1.
  pose proof (FillWin6aA.CSTL_ins_h ds s X HK) as HK1; fold s1 in HK1.
  assert (Hp1 : cells s6a_segs (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) PV 2 2 ws (arr_get (ds_prev s)))
    by (apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; hlia); exact Hprev).
  pose proof (cells_write_cell s6a_segs _ PV 2 2 ws (arr_get (ds_prev s)) Y (arr_get (ds_head s) X) Hp1
                ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hp2.
  replace (PV + 2 * Y) with (PV + Y * 2 ^ 1) in Hp2 by lia.
  assert (HRI2 : SRI (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1))
                        (Z_to_le_bytes 2 (arr_get (ds_head s) X))) s2).
  { eapply (SRI_updPV _ _ s1 _ HRI1 HK1);
    [ apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl | apply sub_franges_here; cbn; lia]
    | intros x Hx; apply wbytes_grows; exact Hx
    | rewrite arr_len_set; subst s1; dsred; exact Kpl
    | refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hp2); intros i Hi; cbn beta; subst s1; dsred;
      subst Y; rewrite arr_get_set; unfold arr_inb; rewrite Kpl;
      destruct (Z.eqb_spec (Z.land str (ds_w_mask s)) i), (Z.eqb_spec i (Z.land str (ds_w_mask s))),
               (Z.leb_spec 0 (Z.land str (ds_w_mask s))), (Z.ltb_spec (Z.land str (ds_w_mask s)) ws);
        cbn [andb]; try reflexivity; lia ]. }
  assert (HK2 : FillWin6aA.CSTL ds s2)
    by (apply FillWin6aA.CSTL_set_prev; [exact HK1 | rewrite arr_len_set; subst s1; dsred; exact Kpl]).
  assert (Hh2 : cells s6a_segs (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1))
                                 (Z_to_le_bytes 2 (arr_get (ds_head s) X))) HD 2 2 hs (arr_get (ds_head s))).
  { apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; hlia);
    apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; hlia); exact Hhead. }
  pose proof (cells_write_cell s6a_segs _ HD 2 2 hs (arr_get (ds_head s)) X (wrap16 str) Hh2
                ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hh3.
  replace (HD + 2 * X) with (HD + X * 2 ^ 1) in Hh3 by lia.
  assert (HRI3 : SRI (wbytes (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1))
                               (Z_to_le_bytes 2 (arr_get (ds_head s) X)))
                       (zw (HD + X * 2 ^ 1)) (Z_to_le_bytes 2 (wrap16 str))) s3).
  { eapply (SRI_updHD _ _ s2 _ HRI2 HK2);
    [ apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl | apply sub_franges_here; cbn; lia]
    | intros x Hx; apply wbytes_grows; exact Hx
    | rewrite arr_len_set; subst s2 s1; dsred; exact Khl
    | refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hh3); intros i Hi; cbn beta; subst s2 s1; dsred;
      rewrite arr_get_set; unfold arr_inb; rewrite Khl;
      destruct (Z.eqb_spec X i), (Z.eqb_spec i X), (Z.leb_spec 0 X), (Z.ltb_spec X hs);
        cbn [andb]; try reflexivity; lia ]. }
  split; [exact HRI3|].
  split; [unfold SetDict6aA.SC; apply FillWin6aA.CSTL_set_head; [exact HK2 | rewrite arr_len_set; subst s2 s1; dsred; exact Khl]|].
  split; [eapply SREGS_via; [eassumption | exact Hfr | reflexivity]|].
  split.
  { unfold IREGSA; subst s3 s2 s1; dsred;
    repeat match goal with |- _ /\ _ => split end;
    first [ regkeep Hfr; assumption
          | let Ax := fresh "Ax" in lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as Ax end;
            rewrite Ax; rewrite ?szwrap32_small by lia; first [reflexivity | f_equal; lia] ]. }
  split.
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.D6U.SetDict6uB.IINV; subst s3 s2 s1; dsred;
    repeat match goal with |- _ /\ _ => split end; try lia;
    first
      [ assumption
      | let i := fresh "i" in let Hi := fresh "Hi" in
        intros i Hi; rewrite arr_get_set;
        destruct (_ && _);
        [ first [ apply Hhb; lia | pose proof (wrap16_range str); lia ]
        | first [ apply Hpb; exact Hi | apply Hhb; exact Hi ] ] ]. }
  split; [fr_weak Hfr|].
  repeat (apply agree_out_wbytes; [| rewrite ?length_Z_to_le_bytes; cbn; lia
                                     | rewrite ?length_Z_to_le_bytes; cbn; lia
                                     | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat];
                                       repeat first [apply sub_franges_here; lia | apply sub_franges_later]]);
  apply agree_out_refl.
Qed.

Lemma is_stepA : forall regs m s str n,
  SRI m s -> SC s -> SREGS S sp regs -> IREGSA regs s str n -> IINV s str n -> 1 <= n ->
  let s3 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.D6U.SetDict6uB.sd_next s str in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAUS.f_deflateSetDictionary + 0x554)) : word) m s6a_rom)
                 (mkst R (if n =? 1 then ((waddr! (AddrAUS.f_deflateSetDictionary + 0x6d0)) : word)
                          else ((waddr! (AddrAUS.f_deflateSetDictionary + 0x554)) : word)) m' s6a_rom)
    /\ SRI m' s3 /\ SC s3 /\ SREGS S sp R /\ IREGSA R s3 (str + 1) (n - 1) /\ IINV s3 (str + 1) (n - 1)
    /\ (forall r : reg, reg_in r is_clobA = false -> getr R r = getr regs r)
    /\ agree_out [(S + 128, 4); (PV, 2 * ws); (HD, 2 * hs)] m m'.
Proof using HAM HD2 HF HFRimg HFW HLFimg HSHW HUB PV2 ROM_local.    
  

  intros regs m s str n HRI HK HSR HIR HIV Hn.
  destruct (Z.eq_dec n 1) as [N1|N1].
  - exact (is_stepA_eq1 regs m s str n HRI HK HSR HIR HIV Hn N1).
  - exact (is_stepA_ne1 regs m s str n HRI HK HSR HIR HIV Hn N1).
Qed.

 
Lemma is_loopA : forall k regs m s str n,
  n = Z.of_nat k -> 1 <= n ->
  SRI m s -> SC s -> SREGS S sp regs -> IREGSA regs s str n -> IINV s str n ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAUS.f_deflateSetDictionary + 0x554)) : word) m s6a_rom)
                 (mkst R ((waddr! (AddrAUS.f_deflateSetDictionary + 0x6d0)) : word) m' s6a_rom)
    /\ SRI m' (fst (setdict_inner k s str n)) /\ SC (fst (setdict_inner k s str n))
    /\ snd (setdict_inner k s str n) = str + n
    /\ SREGS S sp R /\ IREGSA R (fst (setdict_inner k s str n)) (str + n) 0
    /\ IINV (fst (setdict_inner k s str n)) (str + n) 0
    /\ (forall r : reg, reg_in r is_clobA = false -> getr R r = getr regs r)
    /\ agree_out [(S + 128, 4); (PV, 2 * ws); (HD, 2 * hs)] m m'.
Proof using HAM HD2 HF HFRimg HFW HLFimg HSHW HUB PV2 ROM_local.    
  induction k as [|k IH]; intros regs m s str n Hn H1 HRI HK HSR HIR HIV; [lia|].
  destruct (is_stepA regs m s str n HRI HK HSR HIR HIV H1) as (R1 & m1 & Hms1 & HRI1 & HK1 & HSR1 & HIR1 & HIV1 & Hfr1 & Hag1).
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.D6U.SetDict6uB.setdict_inner_S.
  destruct (Z.eqb_spec n 1) as [N1|N1].
  - replace (n =? 1) with true in Hms1 by (symmetry; apply Z.eqb_eq; exact N1).
    replace (n - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia). cbn [negb fst snd].
    exists R1, m1. split; [exact Hms1|]. split; [exact HRI1|]. split; [exact HK1|]. split; [lia|].
    replace (str + n) with (str + 1) by lia. replace 0 with (n - 1) by lia.
    split; [exact HSR1|]. split; [exact HIR1|]. split; [exact HIV1|]. split; [exact Hfr1 | exact Hag1].
  - replace (n =? 1) with false in Hms1 by (symmetry; apply Z.eqb_neq; exact N1).
    replace (n - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
    destruct (IH R1 m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.D6U.SetDict6uB.sd_next s str) (str + 1) (n - 1) ltac:(lia) ltac:(lia) HRI1 HK1 HSR1 HIR1 HIV1)
      as (R2 & m2 & Hms2 & HRI2 & HK2 & Hstr2 & HSR2 & HIR2 & HIV2 & Hfr2 & Hag2).
    replace (str + 1 + (n - 1)) with (str + n) in * by lia.
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HRI2|]. split; [exact HK2|]. split; [exact Hstr2|]. split; [exact HSR2|]. split; [exact HIR2|].
    split; [exact HIV2|]. split; [intros r Hr; rewrite (Hfr2 r Hr); exact (Hfr1 r Hr)|].
    eapply agree_out_trans; [exact Hag1 | exact Hag2].
Qed.

End SDB.
End FXG.
