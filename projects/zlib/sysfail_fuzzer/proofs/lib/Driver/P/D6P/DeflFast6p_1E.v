(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import DeflSlow6_1pE DeflSlow6_2pE DeflSlow6_3pE DeflSlow6_5pE DeflSlow6_6pE.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p Callee6p TreesRod6p TreesApi6p Lmatch6_runp FillWin6ApE FillWin6DpE DeflBlkApi6p DeflKit6pE DeflCall6pE DeflFast6p_ME.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import DeflBlkApi6pE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.    
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.    
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Definition dfCp : cfg :=
  CFG dfFB [] [EVar 1%nat; EVar 35%nat]
      [(addr! (AddrPS.f_deflate_fast + 0x88)); (addr! (AddrPS.f_deflate_fast + 0x98)); (addr! (AddrPS.f_deflate_fast + 0xa8));
       (addr! (AddrPS.f_deflate_fast + 0xc4)); (addr! (AddrPS.f_deflate_fast + 0x140)); (addr! (AddrPS.f_deflate_fast + 0x148));
       (addr! (AddrPS.f_deflate_fast + 0x218)); (addr! (AddrPS.f_deflate_fast + 0x220)); (addr! (AddrPS.f_deflate_fast + 0x250));
       (addr! (AddrPS.f_deflate_fast + 0x2ac));
       (addr! (AddrPS.f_deflate_fast + 0x2b8)); (addr! (AddrPS.f_deflate_fast + 0x31c)); (addr! (AddrPS.f_deflate_fast + 0x324));
       (addr! (AddrPS.f_deflate_fast + 0x3b4)); (addr! (AddrPS.f_deflate_fast + 0x3ec)); (addr! (AddrPS.f_deflate_fast + 0x404));
       (addr! (AddrPS.f_deflate_fast + 0x428)); (addr! (AddrPS.f_deflate_fast + 0x474)); (addr! (AddrPS.f_deflate_fast + 0x47c));
       (addr! (AddrPS.f_deflate_fast + 0x4bc)); (addr! (AddrPS.f_deflate_fast + 0x4f4)); (addr! (AddrPS.f_deflate_fast + 0x50c));
       (addr! (AddrPS.f_deflate_fast + 0x530)); (addr! (AddrPS.f_deflate_fast + 0x578)); (addr! (AddrPS.f_deflate_fast + 0x5b8));
       (addr! (AddrPS.f_deflate_fast + 0x5d0)); (addr! (AddrPS.f_deflate_fast + 0x5f4)); (addr! (AddrPS.f_deflate_fast + 0x63c));
       (addr! (AddrPS.f_deflate_fast + 0x64c));
       AddrPS.f_fill_window; AddrPS.f_longest_match; AddrPS.f__tr_flush_block; AddrPS.f__tr_flush_bits; AddrPS.f_memcpy] [].



Definition HREGS (S sp : Z) (R : bvmap 5 word) : Prop :=
  getr R 8 = zw S /\ getr R 2 = zw (sp - 128) /\ getr R 9 = zw 261 /\ getr R 20 = zw AddrPS.d__length_code
  /\ getr R 21 = zw 18446744073709551615 /\ getr R 22 = zw (S + 212) /\ getr R 23 = zw (S + 5888)
  /\ getr R 24 = zw AddrPS.d__dist_code /\ getr R 25 = zw (S + 2504) /\ getr R 26 = zw 3 /\ getr R 27 = zw 65535.

Lemma HREGS_via : forall S sp R R' L,
  HREGS S sp R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  forallb (fun r : reg => negb (reg_in r L)) [8; 2; 9; 20; 21; 22; 23; 24; 25; 26; 27]%bv = true ->
  HREGS S sp R'.
Proof using .
  intros S sp R R' L (A8 & A2 & A9 & A20 & A21 & A22 & A23 & A24 & A25 & A26 & A27) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X8 & X2 & X9 & X20 & X21 & X22 & X23 & X24 & X25 & X26 & X27 & _).
  unfold HREGS. rewrite !Hfr by assumption.
  repeat split; assumption.
Qed.

 
Definition LREGS (S sp : Z) (R : bvmap 5 word) : Prop :=
  getr R 8 = zw S /\ getr R 2 = zw (sp - 128) /\ getr R 20 = zw AddrPS.d__length_code
  /\ getr R 21 = zw 18446744073709551615 /\ getr R 22 = zw (S + 212) /\ getr R 23 = zw (S + 5888)
  /\ getr R 24 = zw AddrPS.d__dist_code /\ getr R 25 = zw (S + 2504) /\ getr R 26 = zw 3 /\ getr R 27 = zw 65535.

Lemma LREGS_via : forall S sp R R' L,
  LREGS S sp R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  forallb (fun r : reg => negb (reg_in r L)) [8; 2; 20; 21; 22; 23; 24; 25; 26; 27]%bv = true ->
  LREGS S sp R'.
Proof using .
  intros S sp R R' L (A8 & A2 & A20 & A21 & A22 & A23 & A24 & A25 & A26 & A27) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X8 & X2 & X20 & X21 & X22 & X23 & X24 & X25 & X26 & X27 & _).
  unfold LREGS. rewrite !Hfr by assumption.
  repeat split; assumption.
Qed.

Lemma HREGS_LREGS : forall S sp R, HREGS S sp R -> LREGS S sp R.
Proof using . intros S sp R (A8 & A2 & _ & A20 & A21 & A22 & A23 & A24 & A25 & A26 & A27). repeat split; assumption. Qed.

 
Definition TREGS (S sp : Z) (R : bvmap 5 word) : Prop := getr R 8 = zw S /\ getr R 2 = zw (sp - 128).

Lemma TREGS_via : forall S sp R R' L,
  TREGS S sp R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  forallb (fun r : reg => negb (reg_in r L)) [8; 2]%bv = true ->
  TREGS S sp R'.
Proof using .
  intros S sp R R' L (A8 & A2) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X8 & X2 & _).
  unfold TREGS. rewrite !Hfr by assumption. split; assumption.
Qed.

Lemma HREGS_TREGS : forall S sp R, HREGS S sp R -> TREGS S sp R.
Proof using . intros S sp R (A8 & A2 & _). split; assumption. Qed.
Lemma LREGS_TREGS : forall S sp R, LREGS S sp R -> TREGS S sp R.
Proof using . intros S sp R (A8 & A2 & _). split; assumption. Qed.

Definition HPINS : list (Z * expr) :=
  [(8, EVar 32%nat); (2, EVar 33%nat); (9, ELit 261); (20, ELit AddrPS.d__length_code); (21, ELit 18446744073709551615);
   (22, EAdd (EVar 32%nat) (ELit 212)); (23, EAdd (EVar 32%nat) (ELit 5888)); (24, ELit AddrPS.d__dist_code);
   (25, EAdd (EVar 32%nat) (ELit 2504)); (26, ELit 3); (27, ELit 65535)].
 
Definition HPINST : list (Z * expr) :=
  [(8, EVar 32%nat); (2, EVar 33%nat); (9, ELit 261); (20, ELit AddrPS.d__length_code); (21, ELit 18446744073709551615);
   (24, ELit AddrPS.d__dist_code); (26, ELit 3); (27, ELit 65535)].
 
Definition LPINS : list (Z * expr) :=
  [(8, EVar 32%nat); (2, EVar 33%nat); (20, ELit AddrPS.d__length_code); (21, ELit 18446744073709551615);
   (22, EAdd (EVar 32%nat) (ELit 212)); (23, EAdd (EVar 32%nat) (ELit 5888)); (24, ELit AddrPS.d__dist_code);
   (25, EAdd (EVar 32%nat) (ELit 2504)); (26, ELit 3); (27, ELit 65535)].
 
Definition TPINS : list (Z * expr) := [(8, EVar 32%nat); (2, EVar 33%nat)].

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 128).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DFAST_FRAME6p DFAST_FR6p.
Local Abbreviation DI := (DeflKit6pE.DI ROM mem S p zp ds sp DFAST_FRAME6p DFAST_FR6p).
Local Abbreviation BRm := (BR DPSImg.psegsS AddrPS.d_static_l_desc AddrPS.d_static_d_desc AddrPS.d_static_bl_desc (DeflKit6pE.Fd S p zp ds sp DFAST_FRAME6p) mem S p PBL).
Local Abbreviation RZ := (DeflKit6pE.RZ ROM mem S p zp ds sp DFAST_FRAME6p DFAST_FR6p).
Local Abbreviation DI_eqst := (DeflKit6pE.DI_eqst ROM mem S p zp ds sp DFAST_FRAME6p DFAST_FR6p).
Local Abbreviation HREGSs := (HREGS S sp).
Local Abbreviation LREGSs := (LREGS S sp).
Local Abbreviation TREGSs := (TREGS S sp).
Local Abbreviation FPR := (DeflSlow6_6pE.FPR S p).
Local Abbreviation fp_tower := (DeflSlow6_6pE.fp_tower S p zp).
Local Abbreviation fb_bufp := (DeflSlow6_6pE.fb_bufp p).
Local Abbreviation fb_len := DeflSlow6_6pE.fb_len.

Let HL : ZRH6p DFAST_FRAME6p mem S sp p (zin0 zp) ds := ZRH6pE_L _ _ _ _ _ _ _ (dsh_L _ _ _ _ _ _ _ _ _ _ _ HH).
Let HI0 : arr_len (cs_input (ds_strm ds)) = 0 := ZRH6pE_I0 _ _ _ _ _ _ _ (dsh_L _ _ _ _ _ _ _ _ _ _ _ HH).
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6p ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via S sp _ _ _ HRG Hfr); reflexivity.
Local Ltac lregs_via HRG Hfr := apply (LREGS_via S sp _ _ _ HRG Hfr); reflexivity.
Local Ltac tregs_via HRG Hfr := apply (TREGS_via S sp _ _ _ HRG Hfr); reflexivity.

Local Ltac nf := cbn [dfF].

Local Ltac rod_read :=
  lazymatch goal with
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get length_code_a ?i =>
      eapply (length_code_read R6p DPSImg.psegsS m trod_ok6p ltac:(eassumption) i a); first [reflexivity | cbn [tr_length_code R6p]; lia]
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get dist_code_a ?i =>
      eapply (dist_code_read R6p DPSImg.psegsS m trod_ok6p ltac:(eassumption) i a); first [reflexivity | cbn [tr_dist_code R6p]; lia]
  end.

Local Ltac head_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = pb ?t ?i =>
      match goal with H : cells sg m ?P 2 2%nat ?len (arr_get t) |- _ =>
        eapply (pb_read2 sg m P len t i a H); [lia | arr_range_auto | lia] end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                          rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | nf; change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | nf; head_read
            | nf; symex_read_auto
            | nf; rod_read
            | nf; symex_sok_auto
            | nf; symex_store_auto
            | intros; nf; first [apply pb_range | apply wb_range | apply Z.mod_pos_bound; lia | lia] ].

Local Ltac run_gen base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dfVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPSImg.psegsS dfCp fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINS fuel dirs rds pinsx vbx pvx X.
Local Ltac runT fuel dirs rds pinsx vbx pvx X := run_gen HPINST fuel dirs rds pinsx vbx pvx X.
Local Ltac runL fuel dirs rds pinsx vbx pvx X := run_gen LPINS fuel dirs rds pinsx vbx pvx X.
Local Ltac runW fuel dirs rds pinsx vbx pvx X := run_gen TPINS fuel dirs rds pinsx vbx pvx X.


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
Local Ltac ob_sok_a :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac ob_sok_b :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_sc_a :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac ob_sc_b := symex_cbn; symex_auto.
Local Ltac symex_open2 segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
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
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv
            ] ] ] ] ]
    end
  end.
Local Ltac ob_fb_a :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac ob_fb_b := try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac sok_w W :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]);
  solve [ apply symex_store_ok;
          [ lia | lia | lia
          | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply W; lia ] ].
Local Ltac run_tidy_a :=
  lazymatch goal with Hms : msteps _ _ _ |- _ =>
    let T := type of Hms in
    let T1 := eval cbv beta iota delta [sc_denot br_ok flat_ok dj_ok sok_ok r_s r_lo r_hi] in T in
    symex_recast Hms T1 end.
Local Ltac run_tidy_b :=
  lazymatch goal with Hms : msteps _ _ _ |- _ =>
    let T := type of Hms in
    let T2 := eval cbn [r_s r_lo r_hi e_s e_k e_w e_v
         ed vv vf1 vf2 mkE reg_of_nat F0 F0'
         Nat.ltb Nat.leb Nat.sub nth app
         mem_denot msize_bytes] in T in
    symex_recast Hms T2;
    rewrite ?Z.add_0_r in Hms; symex_pc_lit_in Hms end.
Local Ltac side_left :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_genO2 base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dfVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex_open2 DPSImg.psegsS dfCp fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end.
Local Ltac runO fuel dirs rds pinsx vbx pvx X := run_genO2 HPINS fuel dirs rds pinsx vbx pvx X.
Local Ltac runTO fuel dirs rds pinsx vbx pvx X := run_genO2 HPINST fuel dirs rds pinsx vbx pvx X.
Local Ltac runLO fuel dirs rds pinsx vbx pvx X := run_genO2 LPINS fuel dirs rds pinsx vbx pvx X.
Local Ltac runWO fuel dirs rds pinsx vbx pvx X := run_genO2 TPINS fuel dirs rds pinsx vbx pvx X.

Local Ltac open_di HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6p_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped in MF;
  let HRT := fresh "HRT" in let HGOT := fresh "HGOT" in pose proof (proj1 HRC) as HRT; pose proof (proj2 HRC) as HGOT; unfold got6p_clear in HGOT;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let RODS := fresh "RODS" in pose proof (mapped_rod_apart R6p DPSImg.psegsS _ S 5968 trod_ok6p HRT MS ltac:(lia) ltac:(lia)) as RODS;
  let RODP := fresh "RODP" in pose proof (mapped_rod_apart R6p DPSImg.psegsS _ (p_pending_buf p) PBL trod_ok6p HRT MP ltac:(lia) ltac:(pose proof (wf_lbs _ HWF); lia)) as RODP;
  cbn [tr_lo tr_hi tr_sdesc R6p] in RODS, RODP; apply hide in RODS; apply hide in RODP;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MWm := fresh "MWm" in let MPm := fresh "MPm" in let MHm := fresh "MHm" in let MZm := fresh "MZm" in
  let T := fresh "T" in
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MWm; cbv beta in MWm; clear T;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 3 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MPm; cbv beta in MPm; clear T;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 4 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  unfold DFAST_FRAME6p in Hsp, MF.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, zsl_SIZE, DFAST_FRAME6p, DFAST_FR6p in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P20 := fresh "P20" in
  let P21 := fresh "P21" in let P22 := fresh "P22" in let P23 := fresh "P23" in let P24 := fresh "P24" in
  let P25 := fresh "P25" in let P26 := fresh "P26" in let P27 := fresh "P27" in
  pose proof HRG as (P8 & P2 & P9 & P20 & P21 & P22 & P23 & P24 & P25 & P26 & P27).
Local Ltac open_lregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P20 := fresh "P20" in
  let P21 := fresh "P21" in let P22 := fresh "P22" in let P23 := fresh "P23" in let P24 := fresh "P24" in
  let P25 := fresh "P25" in let P26 := fresh "P26" in let P27 := fresh "P27" in
  pose proof HRG as (P8 & P2 & P20 & P21 & P22 & P23 & P24 & P25 & P26 & P27).
Local Ltac open_tregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in pose proof HRG as (P8 & P2).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 | rewrite sxm16 ].

Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].

Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].

Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6pE.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
              | KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_prev ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_head ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_ins_h ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.

Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac the_DI := lazymatch goal with H : DeflKit6pE.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6pE.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.

 



Definition LOC (m : word -> option byte) : Prop :=
  cell DPSImg.psegsS m (SP + 8) 8 4294967295 /\ cell DPSImg.psegsS m (SP + 16) 8 flush.

Lemma LOC_DI : forall m1 m X, LOC m1 -> DI m1 m X -> LOC m.
Proof using HH.
  intros m1 m X (L1 & L2) (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & HAG & _) & (_ & _ & _ & _ & Eout & Hao & Hol)) & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold DFAST_FRAME6p in Hsp.
  unfold LOC. split;
    (eapply (cell_agree_out DPSImg.psegsS (DeflKit6pE.GDo S p zp ds sp DFAST_FRAME6p DFAST_FR6p (ds_strm X)) m1 m);
      [exact HAG | intros x Hx Hin; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.out_GDo _ _ _ _ _ _ _ _ _ _ _ HH _ _ Hin ltac:(lia) ltac:(unfold DFAST_FR6p; lia)) | lia | cbn; lia | assumption]).
Qed.

Local Ltac open_min :=
  let RF := fresh "RF" in
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in
  destruct RF as (Hsp & HS & _); unfold DFAST_FRAME6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.

Local Ltac norm_sx H := rewrite ?le_bytes_sx32 in H.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.

 
 
 

Definition head_pc (X : deflate_state) : word :=
  if 261 <? ds_lookahead X then ((waddr! (AddrPS.f_deflate_fast + 0xc4)) : word) else ((waddr! AddrPS.f_fill_window) : word).

Lemma head_blk : forall regs m1 m X,
  DI m1 m X -> HREGSs regs -> 0 <= ds_lookahead X <= 2 * ws ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_fast + 0x98)) : word) m s6p_rom) (mkst R (head_pc X) m s6p_rom)
    /\ HREGSs R
    /\ (ds_lookahead X <= 261 -> getr R 10 = zw S /\ getr R 1 = ((waddr! (AddrPS.f_deflate_fast + 0xa8)) : word))
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Hlk. open_di HDI. open_hregs HRG. pose proof (wf_wsz _ HWF) as Wws.
  pose proof (ds6p_lookahead _ _ _ _ Hsc) as C180.
  unfold head_pc. destruct (Z.ltb_spec 261 (ds_lookahead X)) as [Hhi|Hlo].
  - run 6%nat [true] [RVal (EVar 35)] NoPins [(35%nat, 65537)] [ds_lookahead X] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [intros; exfalso; lia|]. split; [reg1 HR Hfr | fr_weak Hfr].
  - run 6%nat [false] [RVal (EVar 35)] NoPins [(35%nat, 65537)] [ds_lookahead X] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [intros _; split; reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

 
 
 

Definition fillr_pc (X : deflate_state) : word :=
  if (ds_lookahead X <? 262) && (flush =? 0) then ((waddr! (AddrPS.f_deflate_fast + 0x474)) : word)
  else if ds_lookahead X =? 0 then ((waddr! (AddrPS.f_deflate_fast + 0x47c)) : word)
  else if ds_lookahead X <? 3 then ((waddr! (AddrPS.f_deflate_fast + 0x140)) : word)
  else ((waddr! (AddrPS.f_deflate_fast + 0xc4)) : word).

Lemma fillr_blk : forall regs m1 m X,
  DI m1 m X -> HREGSs regs -> LOC m -> 0 <= ds_lookahead X <= 2 * ws ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_fast + 0xa8)) : word) m s6p_rom) (mkst R (fillr_pc X) m s6p_rom)
    /\ HREGSs R
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG (L8 & L16) Hlk. open_di HDI. open_hregs HRG. pose proof (wf_wsz _ HWF) as Wws.
  pose proof (ds6p_lookahead _ _ _ _ Hsc) as C180.
  assert (RD16 : exists bs, rdn DPSImg.psegsS m (zw (SP + 16)) 8 = Some bs /\ bytes_le_to_Z bs = flush).
  { destruct (cell_read_at DPSImg.psegsS m (SP + 16) 8 _ _ L16 eq_refl) as (bs & B1 & B2). exists bs. split; [exact B1|].
    rewrite B2. apply Z.mod_small. lia. }
  unfold fillr_pc.
  Local Ltac fr_fin HRG Hms HR Hfr := ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr | fr_weak Hfr].
  destruct (Z.eqb_spec flush 0) as [F0|F0].
  - destruct (Z.ltb_spec (ds_lookahead X) 262) as [Hl|Hl]; cbn [andb].
    + run 10%nat [false; true] [RVal (EVar 35); RVal (EVar 34)] NoPins [(35%nat, 65537)] [ds_lookahead X] X.
      fr_fin HRG Hms HR Hfr.
    + replace (ds_lookahead X =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      replace (ds_lookahead X <? 3) with false by (symmetry; apply Z.ltb_ge; lia).
      run 14%nat [false; false; false; false] [RVal (EVar 35); RVal (EVar 34)] NoPins [(35%nat, 65537)] [ds_lookahead X] X.
      fr_fin HRG Hms HR Hfr.
  - rewrite Bool.andb_false_r.
    destruct (Z.eqb_spec (ds_lookahead X) 0) as [L0z|L0z].
    + run 10%nat [true; true] [RVal (EVar 35); RVal (EVar 34)] NoPins [(35%nat, 65537)] [ds_lookahead X] X.
      fr_fin HRG Hms HR Hfr.
    + destruct (Z.ltb_spec (ds_lookahead X) 3) as [L3|L3].
      * run 12%nat [true; false; true] [RVal (EVar 35); RVal (EVar 34)] NoPins [(35%nat, 65537)] [ds_lookahead X] X.
        fr_fin HRG Hms HR Hfr.
      * run 12%nat [true; false; false] [RVal (EVar 35); RVal (EVar 34)] NoPins [(35%nat, 65537)] [ds_lookahead X] X.
        fr_fin HRG Hms HR Hfr.
Qed.

 
 
 

Lemma ret0_blk : forall regs m,
  HREGSs regs ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_fast + 0x474)) : word) m s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate_fast + 0x64c)) : word) m s6p_rom)
    /\ HREGSs R /\ getr R 10 = zw 0
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof using HH.
  intros regs m HRG. open_hregs HRG. open_min.
  run 4%nat NoDirs NoReads NoPins NoBounds (@nil Z) ds.
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

 


 

Definition ins_pc (X : deflate_state) (hh : Z) : word :=
  if hh =? 0 then ((waddr! (AddrPS.f_deflate_fast + 0x140)) : word)
  else if wrap32 (ds_strstart X - hh) <=? ws - 262 then ((waddr! AddrPS.f_longest_match) : word)
  else ((waddr! (AddrPS.f_deflate_fast + 0x140)) : word).

Lemma ins_blk : forall regs m1 m X,
  DI m1 m X -> HREGSs regs ->
  0 <= ds_strstart X -> ds_strstart X + 3 <= 2 * ws ->
  0 <= ds_ins_h X < 2 ^ 31 -> ds_hash_mask X = hs - 1 -> ds_w_mask X = ws - 1 -> 0 <= ds_hash_shift X < 32 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  (forall j, 0 <= j < hs -> 0 <= arr_get (ds_head X) j < 65536) ->
  let str := ds_strstart X in
  let h := update_hash X (ds_ins_h X) (arr_get (ds_window X) (str + 2)) in
  let hh := arr_get (ds_head X) h in
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_fast + 0xc4)) : word) m s6p_rom) (mkst R (ins_pc X hh) M s6p_rom)
    /\ DI m1 M (ins_str X str)
    /\ HREGSs R /\ getr R 11 = zw hh
    /\ (ins_pc X hh = ((waddr! AddrPS.f_longest_match) : word) ->
        getr R 10 = zw S /\ getr R 1 = ((waddr! (AddrPS.f_deflate_fast + 0x31c)) : word))
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Hs0 Hs3 Hih Hhm Hwm Hsh Hwb Hhb str h hh.
  open_di HDI. open_hregs HRG.
  pose proof (wf_wsz _ HWF) as Wws. pose proof (wf_hsz _ HWF) as Whs.
  pose proof (ds6p_strstart _ _ _ _ Hsc) as C172. pose proof (ds6p_window _ _ _ _ Hsc) as C96.
  pose proof (ds6p_hash_shift _ _ _ _ Hsc) as C144. pose proof (ds6p_ins_h _ _ _ _ Hsc) as C128.
  pose proof (ds6p_hash_mask _ _ _ _ Hsc) as C140. pose proof (ds6p_w_mask _ _ _ _ Hsc) as C88.
  pose proof (ds6p_head _ _ _ _ Hsc) as C120. pose proof (ds6p_prev _ _ _ _ Hsc) as C112.
  pose proof (ds6p_w_size _ _ _ _ Hsc) as C80.
  rewrite Hhm in C140. rewrite Hwm in C88. rewrite Ews in C80.
  set (hx := Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h X) (ds_hash_shift X)) (wb (ds_window X) (str + 2))) (hs - 1)).
  assert (Ehx : hx = h).
  { subst hx h. rewrite (wb_get (ds_window X) ltac:(intros j Hj; apply Hwb; rewrite <- Lw; exact Hj)) by (rewrite Lw; lia).
    rewrite <- Hhm. apply update_hash_sllw; try reflexivity; lia. }
  pose proof (land_mask_range (Z.lxor (zaluw ALU_SLL (ds_ins_h X) (ds_hash_shift X)) (wb (ds_window X) (str + 2))) (hs - 1) ltac:(lia)) as Rhx.
  fold hx in Rhx.
  set (Y := Z.land (ws - 1) str).
  assert (RY : 0 <= Y <= ws - 1) by (subst Y; rewrite Z.land_comm; apply land_mask_range; lia).
  assert (Rhh : 0 <= hh < 65536) by (subst hh; apply Hhb; rewrite <- Ehx; lia).
  assert (Epb : pb (ds_head X) hx = hh) by (subst hh; rewrite <- Ehx; apply pb_get; [intros j Hj; apply Hhb; rewrite <- Lh; exact Hj | rewrite Lh; lia]).
  apartF 1%nat 3%nat A13. apartF 1%nat 4%nat A14.
  unfold ins_pc. fold str.
  Local Ltac ins_fin HDI Hms HRG HR Hfr X str h hh hx Ehx Hwm Y :=
    clear_aparts; rewrite ?dfF_0, ?dfF_1, ?dfF_2, ?dfF_3 in Hms; norm_sx Hms;
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KInsH; KPrev Y (arr_get (ds_head X) hx); KHead hx (wrap16 str)];
    lazymatch type of Hms with msteps _ _ (mkst ?R _ ?M _) => exists R, M end;
    split; [exact Hms|];
    split;
    [ eq_DI;
      change (ins_str X str) with (set_head (set_prev (set_ins_h X h) (arr_set (ds_prev X) (Z.land str (ds_w_mask X)) hh))
                                            (arr_set (ds_head X) h (wrap16 str)));
      subst hh; rewrite <- Ehx; st_close ltac:(first [subst hx; reflexivity | rewrite Hwm; apply Z.land_comm])
    | split; [hregs_via HRG Hfr|];
      split; [reg1 HR Hfr|];
      split; [let HX := fresh "HX" in intros HX; first [exfalso; discriminate HX | split; reg1 HR Hfr]|];
      split; [reg1 HR Hfr | fr_weak Hfr] ].
  destruct (Z.eqb_spec hh 0) as [Hz|Hnz].
  - runO 50%nat [true]
      [RVal (EVar 37); RVal (EVar 35); RVal (EVar 36); RVal (EVar 42); RVal (EVar 41); RVal (EVar 38);
       RVal (EApp1 0%nat (EAdd (EVar 35) (ELit 2))); RVal (EVar 40); RVal (EVar 39); RVal (EVar 43)]
      NoPins
      [(35%nat, 65537); (36%nat, 2 ^ 63); (37%nat, 32); (38%nat, 2 ^ 31); (39%nat, 65536); (40%nat, 65536);
       (41%nat, 2 ^ 63); (42%nat, 2 ^ 63); (43%nat, 65536)]
      [str; W; ds_hash_shift X; ds_ins_h X; hs - 1; ws - 1; HD; PV; pb (ds_head X) hx]
      X.
    6: run_tidy_a.
    6: run_tidy_b.
     
    5: ob_sok_a.
    11: ob_sok_b; side_left.
    10: ob_sok_b; side_left.
    9: ob_sok_b; side_left.
    8: ob_sok_b; side_left.
    7: ob_sok_b; side_left.
    6: ob_sok_b; side_left.
    5: ob_sok_b; side_left.
    4: ob_fb_a.
    7: ob_fb_b; side_left.
    6: ob_fb_b; side_left.
    5: ob_fb_b; side_left.
    4: ob_fb_b; side_left.
    3: ob_vb; side_left.
    2: ob_pins; side_left.
    1: ob_sc_a.
    11: ob_sc_b; side_left.
    10: ob_sc_b; side_left.
    9: ob_sc_b; side_left.
    8: ob_sc_b; side_left.
    7: ob_sc_b; side_left.
    6: ob_sc_b; side_left.
    5: ob_sc_b; side_left.
    4: ob_sc_b; side_left.
    3: ob_sc_b; side_left.
    2: ob_sc_b; side_left.
    1: ob_sc_b; side_left.
    ins_fin HDI Hms HRG HR Hfr X str h hh hx Ehx Hwm Y.
  - assert (Hc1 : szwrap 32 (ws + -262) mod 2 ^ 64 = ws - 262) by (rewrite (szwrap_small 32) by lia; rewrite Z.mod_small by lia; lia).
    assert (Hc2 : szwrap 32 (str - pb (ds_head X) hx) mod 2 ^ 64 <= ws - 262 <-> wrap32 (str - hh) <= ws - 262)
      by (rewrite Epb; apply szwrap32_u64_le; lia).
    destruct (Z.leb_spec (wrap32 (str - hh)) (ws - 262)) as [Hnear|Hfar].
    + runO 50%nat [false; true]
        [RVal (EVar 37); RVal (EVar 35); RVal (EVar 36); RVal (EVar 42); RVal (EVar 41); RVal (EVar 38);
         RVal (EApp1 0%nat (EAdd (EVar 35) (ELit 2))); RVal (EVar 40); RVal (EVar 39); RVal (EVar 43); RVal (EVar 44)]
        NoPins
        [(35%nat, 65537); (36%nat, 2 ^ 63); (37%nat, 32); (38%nat, 2 ^ 31); (39%nat, 65536); (40%nat, 65536);
         (41%nat, 2 ^ 63); (42%nat, 2 ^ 63); (43%nat, 65536); (44%nat, 65537)]
        [str; W; ds_hash_shift X; ds_ins_h X; hs - 1; ws - 1; HD; PV; pb (ds_head X) hx; ws]
        X.
      6: run_tidy_a.
      6: run_tidy_b.
       
      5: ob_sok_a.
      11: ob_sok_b; side_left.
      10: ob_sok_b; side_left.
      9: ob_sok_b; side_left.
      8: ob_sok_b; side_left.
      7: ob_sok_b; side_left.
      6: ob_sok_b; side_left.
      5: ob_sok_b; side_left.
      4: ob_fb_a.
      7: ob_fb_b; side_left.
      6: ob_fb_b; side_left.
      5: ob_fb_b; side_left.
      4: ob_fb_b; side_left.
      3: ob_vb; side_left.
      2: ob_pins; side_left.
      1: ob_sc_a.
      15: ob_sc_b; side_left.
      14: ob_sc_b; side_left.
      13: ob_sc_b; side_left.
      12: ob_sc_b; side_left.
      11: ob_sc_b; side_left.
      10: ob_sc_b; side_left.
      9: ob_sc_b; side_left.
      8: ob_sc_b; side_left.
      7: ob_sc_b; side_left.
      6: ob_sc_b; side_left.
      5: ob_sc_b; side_left.
      4: ob_sc_b; side_left.
      3: ob_sc_b; side_left.
      2: ob_sc_b; side_left.
      1: ob_sc_b; side_left.
      ins_fin HDI Hms HRG HR Hfr X str h hh hx Ehx Hwm Y.
    + runO 50%nat [false; false]
        [RVal (EVar 37); RVal (EVar 35); RVal (EVar 36); RVal (EVar 42); RVal (EVar 41); RVal (EVar 38);
         RVal (EApp1 0%nat (EAdd (EVar 35) (ELit 2))); RVal (EVar 40); RVal (EVar 39); RVal (EVar 43); RVal (EVar 44)]
        NoPins
        [(35%nat, 65537); (36%nat, 2 ^ 63); (37%nat, 32); (38%nat, 2 ^ 31); (39%nat, 65536); (40%nat, 65536);
         (41%nat, 2 ^ 63); (42%nat, 2 ^ 63); (43%nat, 65536); (44%nat, 65537)]
        [str; W; ds_hash_shift X; ds_ins_h X; hs - 1; ws - 1; HD; PV; pb (ds_head X) hx; ws]
        X.
      6: run_tidy_a.
      6: run_tidy_b.
       
      5: ob_sok_a.
      11: ob_sok_b; side_left.
      10: ob_sok_b; side_left.
      9: ob_sok_b; side_left.
      8: ob_sok_b; side_left.
      7: ob_sok_b; side_left.
      6: ob_sok_b; side_left.
      5: ob_sok_b; side_left.
      4: ob_fb_a.
      7: ob_fb_b; side_left.
      6: ob_fb_b; side_left.
      5: ob_fb_b; side_left.
      4: ob_fb_b; side_left.
      3: ob_vb; side_left.
      2: ob_pins; side_left.
      1: ob_sc_a.
      15: ob_sc_b; side_left.
      14: ob_sc_b; side_left.
      13: ob_sc_b; side_left.
      12: ob_sc_b; side_left.
      11: ob_sc_b; side_left.
      10: ob_sc_b; side_left.
      9: ob_sc_b; side_left.
      8: ob_sc_b; side_left.
      7: ob_sc_b; side_left.
      6: ob_sc_b; side_left.
      5: ob_sc_b; side_left.
      4: ob_sc_b; side_left.
      3: ob_sc_b; side_left.
      2: ob_sc_b; side_left.
      1: ob_sc_b; side_left.
      ins_fin HDI Hms HRG HR Hfr X str h hh hx Ehx Hwm Y.
Qed.

 
 
 

Definition hck_pc (X : deflate_state) : word :=
  if ds_match_length X <? 3 then ((waddr! (AddrPS.f_deflate_fast + 0x324)) : word) else ((waddr! (AddrPS.f_deflate_fast + 0x148)) : word).

Lemma hck_blk : forall regs m1 m X,
  DI m1 m X -> HREGSs regs -> 0 <= ds_match_length X <= 258 ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_fast + 0x140)) : word) m s6p_rom) (mkst R (hck_pc X) m s6p_rom)
    /\ HREGSs R /\ getr R 10 = zw (ds_match_length X)
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Hml. open_di HDI. open_hregs HRG.
  pose proof (ds6p_match_length _ _ _ _ Hsc) as C160.
  unfold hck_pc. destruct (Z.ltb_spec (ds_match_length X) 3) as [Hlt|Hge].
  - run 4%nat [true] [RVal (EVar 35)] NoPins [(35%nat, 259)] [ds_match_length X] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
  - run 4%nat [false] [RVal (EVar 35)] NoPins [(35%nat, 259)] [ds_match_length X] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

 
 
 

Definition lmret_pc (ml : Z) : word :=
  if ml <? 3 then ((waddr! (AddrPS.f_deflate_fast + 0x324)) : word) else ((waddr! (AddrPS.f_deflate_fast + 0x148)) : word).

Lemma lmret_blk : forall regs m1 m X ml,
  DI m1 m X -> HREGSs regs -> getr regs 10 = zw ml -> 0 <= ml <= 258 ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_fast + 0x31c)) : word) m s6p_rom) (mkst R (lmret_pc ml) M s6p_rom)
    /\ DI m1 M (set_match_length X ml)
    /\ HREGSs R /\ getr R 10 = zw ml
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X ml HDI HRG Q10 Hml. open_di HDI. open_hregs HRG.
  pose proof (ds6p_match_length _ _ _ _ Hsc) as C160.
  unfold lmret_pc.
  Local Ltac lmr_fin HDI HRG Hms HR Hfr :=
    clear_aparts; rewrite ?dfF_0, ?dfF_1, ?dfF_2, ?dfF_3 in Hms; norm_sx Hms;
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KMatchLength];
    ex2; split; [exact Hms|]; split; [first [the_DI | eq_DI; st_close idtac]|];
    split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr].
  destruct (Z.ltb_spec ml 3) as [Hlt|Hge].
  - run 4%nat [false] NoReads [(10, EVar 35%nat)] [(35%nat, 259)] [ml] X.
    lmr_fin HDI HRG Hms HR Hfr.
  - run 4%nat [true] NoReads [(10, EVar 35%nat)] [(35%nat, 259)] [ml] X.
    lmr_fin HDI HRG Hms HR Hfr.
Qed.

End Walk.
End FXG.
