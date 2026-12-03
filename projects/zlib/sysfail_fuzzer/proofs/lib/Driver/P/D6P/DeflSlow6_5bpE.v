(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate DeflSlow6_5bpE to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6S/DeflSlow6_5b.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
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
  RomRead TreesRod FlushBlockModel BitsLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Callee6p TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1pE DeflSlow6_2pE DeflSlow6_3pE DeflSlow6_5pE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import DeflBlkApi6pE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.    
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.    
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
Import ListNotations.
Local Open Scope Z_scope.
 
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Lemma lxor_m1 : forall a, Z.lxor a (-1) = - a - 1.
Proof using . intros a. rewrite Z.lxor_m1_r. unfold Z.lnot. lia. Qed.

Lemma mod_pow2_le : forall x j k, 0 <= j <= k -> (x mod 2 ^ k) mod 2 ^ j = x mod 2 ^ j.
Proof using .
  intros x j k Hjk. replace (2 ^ k) with (2 ^ j * 2 ^ (k - j)) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  rewrite Z.rem_mul_r by lia. rewrite Z.mul_comm, Z.mod_add by lia. apply Z.mod_mod. lia.
Qed.

Lemma szwrap32_modj : forall a j, 0 <= j <= 32 -> (szwrap 32 a) mod 2 ^ j = a mod 2 ^ j.
Proof using .
  intros a j Hj. rewrite <- (mod_pow2_le (szwrap 32 a) j 32) by lia. rewrite szwrap_eqm by lia. apply mod_pow2_le; lia.
Qed.

 
Lemma szwrap32_shift : forall b, exists q, szwrap 32 b = b + q * 2 ^ 32.
Proof using .
  intros b. unfold szwrap. exists (- ((b + 2 ^ (32 - 1)) / 2 ^ 32)).
  pose proof (Z.div_mod (b + 2 ^ (32 - 1)) (2 ^ 32) ltac:(lia)). lia.
Qed.

Lemma shr8_mod8 : forall x, (x / 2 ^ 8) mod 2 ^ 8 = (x mod 2 ^ 16) / 2 ^ 8.
Proof using .
  intros x. rewrite (Z.div_mod x (2 ^ 16)) at 1 by lia.
  replace (2 ^ 16 * (x / 2 ^ 16) + x mod 2 ^ 16) with (x mod 2 ^ 16 + (x / 2 ^ 16 * 2 ^ 8) * 2 ^ 8) by lia.
  rewrite Z.div_add by lia. rewrite Z.mod_add by lia.
  apply Z.mod_small. pose proof (Z.mod_pos_bound x (2 ^ 16) ltac:(lia)). split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
Qed.

Lemma tdist_lo : forall a b,
  (wrap16 (wrap32 (a - 1 - b))) mod 2 ^ 8 = (szwrap 32 (a + Z.lxor (szwrap 32 b) (-1))) mod 2 ^ 8.
Proof using .
  intros a b. rewrite lxor_m1, szwrap32_modj, wrap16_mod, wrap32_mod by lia. rewrite !mod_pow2_le by lia.
  destruct (szwrap32_shift b) as [q Eq]. rewrite Eq.
  replace (a + (- (b + q * 2 ^ 32) - 1)) with ((a - 1 - b) + (- q * 2 ^ 24) * 2 ^ 8) by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma tdist_hi : forall a b,
  (Z.shiftr (wrap16 (wrap32 (a - 1 - b))) 8) mod 2 ^ 8 = ((szwrap 32 (a + Z.lxor (szwrap 32 b) (-1))) mod 2 ^ 64 / 2 ^ 8) mod 2 ^ 8.
Proof using .
  intros a b. rewrite Z.shiftr_div_pow2 by lia. rewrite !shr8_mod8. f_equal.
  rewrite lxor_m1, wrap16_mod, wrap32_mod. rewrite !mod_pow2_le by lia. rewrite szwrap32_modj by lia.
  destruct (szwrap32_shift b) as [q Eq]. rewrite Eq.
  replace (a + (- (b + q * 2 ^ 32) - 1)) with ((a - 1 - b) + (- q * 2 ^ 16) * 2 ^ 16) by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma tdist_D : forall a b,
  (a + Z.lxor (szwrap 32 b) (-1) + -1) mod 2 ^ 16 = (a - b + -2) mod 2 ^ 16.
Proof using .
  intros a b. rewrite lxor_m1. destruct (szwrap32_shift b) as [q Eq]. rewrite Eq.
  replace (a + (- (b + q * 2 ^ 32) - 1) + -1) with ((a - b + -2) + (- q * 2 ^ 16) * 2 ^ 16) by lia.
  apply Z.mod_add. lia.
Qed.

End FXG.
Ltac unhide H := unfold hidden in H.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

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
Local Abbreviation SP := (sp - 128).
Hypothesis HH : DSH ROM mem S p zp ds flush ra sp.
Local Abbreviation DI := (DeflSlow6_1pE.DI ROM mem S p zp ds sp).
Local Abbreviation BRm := (BR DPSImg.psegsS AddrPS.d_static_l_desc AddrPS.d_static_d_desc AddrPS.d_static_bl_desc (DeflSlow6_1pE.Fd S p zp ds sp) mem S p PBL).
Local Abbreviation RZ := (DeflSlow6_1pE.RZ ROM mem S p zp ds sp).

Let HL : ZRH6p DSLOW_FRAME6 mem S sp p (zin0 zp) ds := ZRH6pE_L _ _ _ _ _ _ _ (dsh_L _ _ _ _ _ _ _ _ _ HH).
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation HREGS := (DeflSlow6_1pE.HREGS S sp).
Local Abbreviation DI_eqst := (DeflSlow6_1pE.DI_eqst ROM mem S p zp ds sp).
Local Abbreviation LOC := (DeflSlow6_2pE.LOC4 sp).

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via S sp _ _ _ HRG Hfr); reflexivity.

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
    symex DPSImg.psegsS DeflSlow6_2pE.dsC6p fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINS fuel dirs rds pinsx vbx pvx X.
 
Local Ltac runT fuel dirs rds pinsx vbx pvx X := run_gen HPINST fuel dirs rds pinsx vbx pvx X.

Local Ltac symex_cbn_inF H :=
  cbv beta iota delta [sc_denot br_ok flat_ok dj_ok sok_ok r_s r_lo r_hi] in H;
  cbn [r_s r_lo r_hi e_s e_k e_w e_v
       ed vv vf1 vf2 mkE reg_of_nat F0 F0'
       Nat.ltb Nat.leb Nat.sub nth app
       mem_denot msize_bytes] in H;
  rewrite ?Z.add_0_r in H.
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
              symex_cbn_inF Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.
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
Local Ltac ob_fb_a :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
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
Local Ltac run_genO base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dfVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex_open DPSImg.psegsS DeflSlow6_2pE.dsC6p fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end.
Local Ltac ob_sok_pre :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]).
Local Ltac sto0 W :=
  ob_sok_pre; apply symex_store_ok;
  [lia | lia | lia | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply W; clear - Hx; lia].
Local Ltac sto1 W H1 :=
  ob_sok_pre; apply symex_store_ok;
  [lia | lia | lia | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply W; clear - Hx H1; lia].
Local Ltac sto2 W H1 H2 :=
  ob_sok_pre; apply symex_store_ok;
  [lia | lia | lia | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply W; clear - Hx H1 H2; lia].
Local Ltac fb_w := intros; nf; first [apply pb_range | apply wb_range | apply Z.mod_pos_bound; lia | lia].
Local Ltac sc_rd := symex_cbn; symex_read_auto.
Local Ltac sc_ar := symex_cbn; (lazymatch goal with |- ?G => symex_arith_prop G end); lia.
Local Ltac sc_rod := symex_cbn; nf; rod_read.
Local Ltac sc_rdn := symex_cbn; nf; symex_read_auto.
Local Ltac sc_ap ED A := symex_cbn; rewrite ?ED; unhide A; lia.
Local Ltac rg_ap ED A := ob_sok_pre; rewrite ?ED; unhide A; lia.
Local Ltac sc_dcf ED HRT D m :=
  symex_cbn; rewrite ED; nf;
  eapply (dist_code_read R6p DPSImg.psegsS m trod_ok6p HRT (256 + D / 2 ^ 7)); first [reflexivity | cbn [tr_dist_code R6p]; lia].

 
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
  pose proof (region_facts _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let RODS := fresh "RODS" in pose proof (mapped_rod_apart R6p DPSImg.psegsS _ S 5968 trod_ok6p HRT MS ltac:(lia) ltac:(lia)) as RODS;
  let RODP := fresh "RODP" in pose proof (mapped_rod_apart R6p DPSImg.psegsS _ (p_pending_buf p) PBL trod_ok6p HRT MP ltac:(lia) ltac:(pose proof (wf_lbs _ HWF); lia)) as RODP;
  cbn [tr_lo tr_hi tr_sdesc R6p] in RODS, RODP; apply hide in RODS; apply hide in RODP;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MWm := fresh "MWm" in let MPm := fresh "MPm" in let MHm := fresh "MHm" in let MZm := fresh "MZm" in
  let T := fresh "T" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MWm; cbv beta in MWm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ HH 3 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MPm; cbv beta in MPm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ HH 4 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, zsl_SIZE, DSLOW_FRAME6 in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P21 := fresh "P21" in let P22 := fresh "P22" in
  let P27 := fresh "P27" in let P20 := fresh "P20" in let P23 := fresh "P23" in let P24 := fresh "P24" in let P26 := fresh "P26" in
  pose proof HRG as (P8 & P2 & P21 & P22 & P27 & P20 & P23 & P24 & P26).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].

Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].

Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].

 
Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflSlow6_1pE.DI _ ?mem ?S ?p ?zp ?ds ?sp ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_ins_h ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pending ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_length ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_match ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_available ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_out ROM mem S p zp ds _ _ sp HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
              | KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_prev ROM mem S p zp ds _ _ sp HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_head ROM mem S p zp ds _ _ sp HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFrame => pose proof (DI_st_frame ROM mem S p zp ds _ _ sp HH m1 M1 X a bs H1 ltac:(lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.

 
Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

 
Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

 
Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.
Local Ltac stp1 := lazymatch goal with |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f) end.
Local Ltac stl Elen :=
  st_leaf ltac:(first [rewrite Elen | rewrite (proj2 (Z.ltb_lt _ _)) by lia | rewrite (proj2 (Z.ltb_ge _ _)) by lia | rewrite Z.shiftr_div_pow2 by lia]).
Local Ltac stl_g Elen :=
  st_leaf ltac:(first [rewrite Elen | rewrite (proj2 (Z.ltb_ge _ _)) by lia | rewrite (proj2 (Z.ltb_lt _ _)) by lia | rewrite Z.shiftr_div_pow2 by lia]).

 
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


 
Local Ltac open_min :=
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in
  destruct RF as (Hsp & HS & _);
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ HH) as Hfl.

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.

Ltac norm_sx H := rewrite ?le_bytes_sx32 in H.



Local Abbreviation PLR := (DeflSlow6_2pE.PLR).
Local Abbreviation ILS := (DeflSlow6_5pE.ILS).
Local Abbreviation sdist_D := (DeflSlow6_5pE.sdist_D).
Local Abbreviation dist_st := (DeflSlow6_5pE.dist_st).

Lemma dist_blk_far : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> PLR regs X ->
  3 <= ds_prev_length X <= 258 -> 0 <= ds_strstart X <= 2 * ws -> 0 <= ds_prev_match X < 2 ^ 32 ->
  0 <= ds_lookahead X <= 2 * ws -> 3 <= ds_strstart X + ds_lookahead X -> ds_prev_length X - 1 <= ds_lookahead X ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * lbs -> 0 <= ds_sym_end X < 2 ^ 18 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc X) i < 65536) ->
  sdist_D X < 32768 -> 256 <= sdist_D X ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_slow + 0x1e0)) : word) m s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate_slow + 0x2f8)) : word) M s6p_rom)
    /\ DI m1 M (dist_st X)
    /\ HREGS R
    /\ ILS R (ds_strstart X + 1) (ds_strstart X + ds_lookahead X - 3) (ds_prev_length X - 3) (ds_sym_next X + 3) (ds_sym_end X)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG [Q10 Q12] Hpl Hstr Hpm Hlk Hsl3 Hpl1 Hsn0 Hsn3 Hse Hfc Hfd HDlt Hfar. unfold sdist_D in HDlt, Hfar.
  open_di HDI. open_hregs HRG.
  pose proof (wf_wsz _ HWF) as Wws. pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (ds6p_sym_buf _ _ _ _ Hsc) as C5888. rewrite Elbs in C5888.
  pose proof (ds6p_sym_next _ _ _ _ Hsc) as C5900. pose proof (ds6p_sym_end _ _ _ _ Hsc) as C5904.
  pose proof (ds6p_prev_match _ _ _ _ Hsc) as C164. pose proof (ds6p_strstart _ _ _ _ Hsc) as C172.
  pose proof (ds6p_lookahead _ _ _ _ Hsc) as C180. pose proof (ds6p_prev_length _ _ _ _ Hsc) as C184.
  replace (S + 5904) with (S + 5888 + 16) in C5904 by lia. replace (S + 5900) with (S + 5888 + 12) in C5900 by lia.
  pose proof Har as (Cfc & _ & Cfd & _).
  set (str := ds_strstart X) in *. set (pl := ds_prev_length X) in *. set (sn := ds_sym_next X) in *.
  set (pm := ds_prev_match X) in *. set (lk := ds_lookahead X) in *.
  assert (Hlc : (pl + -3) mod 2 ^ 8 = pl - 3) by (rewrite Z.mod_small by lia; lia).
  assert (Elen : wrap8 (pl - 3) = pl - 3) by (rewrite wrap8_mod'; apply Z.mod_small; lia).
  set (D := (str - pm + -2) mod 2 ^ 16) in *.
  assert (HD : 0 <= D < 65536) by (subst D; apply Z.mod_pos_bound; lia).
  assert (HD7 : 0 <= D / 2 ^ 7 < 256) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  pose proof (tdist_D str pm) as ED. fold D in ED.
  pose proof (length_code_bound (pl - 3)) as Hcode. pose proof (dist_code_bound D) as HdcN. pose proof (dist_code_bound (256 + D / 2 ^ 7)) as HdcF.
  pose proof (tdist_lo str pm) as Eb0. pose proof (tdist_hi str pm) as Eb1.
  assert (Emi : szwrap 32 (str + lk + -3) = str + lk - 3) by (rewrite szwrap_small by lia; lia).
  unhide HGOT. unhide RODS. unhide RODP.
  pose proof (tab_cell8 DPSImg.psegsS m AddrPS.d__length_code _ 2 0 got6p_ok ltac:(intros x Hx; apply HGOT; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as G1.
  pose proof (tab_cell8 DPSImg.psegsS m AddrPS.d__length_code _ 2 1 got6p_ok ltac:(intros x Hx; apply HGOT; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as G2.
  cbn beta in G1, G2. change (0 =? 0) with true in G1. change (1 =? 0) with false in G2. cbv iota in G1. cbv iota in G2.
  replace (AddrPS.d__length_code + 8 * 0) with (0 + AddrPS.d__length_code) in G1 by reflexivity. replace (AddrPS.d__length_code + 8 * 1) with (0 + (addr! (AddrPS.d__length_code + 0x8))) in G2 by reflexivity.
   
  pose proof (mapped_clear_apart m S 5968 AddrPS.d__length_code (addr! (AddrPS.d__length_code + 0x10)) HGOT MS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as GOTS.
  pose proof (mapped_clear_apart m PB PBL AddrPS.d__length_code (addr! (AddrPS.d__length_code + 0x10)) HGOT MP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as GOTP.
  clear HGOT.
  assert (RS2 : S + 5968 <= AddrPS.d__dist_code \/ (addr! (AddrPS.d_base_dist + AddrPS.dz_base_dist)) <= S) by (destruct RODS as [RS _]; lia).
  assert (RP2 : PB + PBL <= AddrPS.d__dist_code \/ (addr! (AddrPS.d_base_dist + AddrPS.dz_base_dist)) <= PB) by (destruct RODP as [RP _]; lia).
  assert (GS2 : S + 5968 <= AddrPS.d__length_code \/ (addr! (AddrPS.d__length_code + 0x10)) <= S) by lia.
  assert (GP2 : PB + PBL <= AddrPS.d__length_code \/ (addr! (AddrPS.d__length_code + 0x10)) <= PB) by lia.
  clear RODS RODP GOTS GOTP.
   
  apply hide in RS2. apply hide in RP2. apply hide in GS2. apply hide in GP2.
  apartF 1%nat 5%nat A15. apply hide in A15.
  

  Local Ltac d_finA HDI Hms HRG HR Hfr X str pl sn pm D dc Elbs Elen :=
    clear_aparts; rewrite ?dfF_0, ?dfF_1, ?dfF_2, ?dfF_3 in Hms;
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KSymNext; KPb (lbs + sn) (wrap16 (wrap32 (str - 1 - pm))); KSymNext; KPb (lbs + sn + 1) (Z.shiftr (wrap16 (wrap32 (str - 1 - pm))) 8);
       KSymNext; KPb (lbs + sn + 2) (wrap8 (pl - 3));
       KFc TL (arr_get length_code_a (pl - 3) + 257) (arr_get (ds_dyn_ltree_fc X) (arr_get length_code_a (pl - 3) + 257) + 1);
       KLookahead; KPrevLength;
       KFc TD dc (arr_get (ds_dyn_dtree_fc X) dc + 1)];
    lazymatch type of Hms with msteps _ _ (mkst ?R _ ?M _) => exists R, M end;
    split; [exact Hms|].
  Local Ltac d_finB HDI Hms HRG HR Hfr X str pl sn pm D dc Elbs Elen :=
    split;
    [ lazymatch goal with H : DeflSlow6_1pE.DI _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end;
      unfold dist_st; rewrite Elbs; unfold sdist, sdist_D, d_code; subst str pl sn pm D;
      st_close ltac:(first [rewrite Elen | rewrite (proj2 (Z.ltb_lt _ _)) by lia | rewrite (proj2 (Z.ltb_ge _ _)) by lia | rewrite Z.shiftr_div_pow2 by lia])
    | split; [hregs_via HRG Hfr|];
      split; [unfold ILS; subst str pl sn pm D; repeat split; reg1 HR Hfr | fr_weak Hfr] ].
   
  Local Ltac d_finB1 HDI Hms HRG HR Hfr X str pl sn pm D dc Elbs Elen :=
    split;
    [ lazymatch goal with H : DeflSlow6_1pE.DI _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end;
      unfold dist_st; rewrite Elbs; unfold sdist, sdist_D, d_code; subst str pl sn pm D;
      st_close ltac:(first [rewrite Elen | rewrite (proj2 (Z.ltb_lt _ _)) by lia | rewrite (proj2 (Z.ltb_ge _ _)) by lia | rewrite Z.shiftr_div_pow2 by lia])
    | idtac ].
  Local Ltac d_finB2 HDI Hms HRG HR Hfr X str pl sn pm D dc Elbs Elen :=
    split; [hregs_via HRG Hfr|].
  Local Ltac d_finB3 HDI Hms HRG HR Hfr X str pl sn pm D dc Elbs Elen :=
    split; [unfold ILS; subst str pl sn pm D; repeat split; reg1 HR Hfr | fr_weak Hfr].
  Local Ltac d_fin HDI Hms HRG HR Hfr X str pl sn pm D dc Elbs Elen :=
    d_finA HDI Hms HRG HR Hfr X str pl sn pm D dc Elbs Elen; d_finB HDI Hms HRG HR Hfr X str pl sn pm D dc Elbs Elen.
  unfold d_code. fold D in Hfar.
  replace (D <? 256) with false by (symmetry; apply Z.ltb_ge; exact Hfar).
  run_genO HPINST 70%nat [false]
    [RVal (EVar 40%nat); RVal (EAdd (EVar 38%nat) (EVar 39%nat)); RVal (EVar 37); RVal (EVar 35); RVal (EVar 44);
     RVal (EVar 41); RVal (EApp1 2%nat (EAdd (EVar 41) (ELit 257))); RVal (EVar 36); RVal (EVar 42);
     RVal (EApp1 3%nat (EVar 42)); RVal (EVar 45)]
    [(12, EVar 36%nat); (22, EVar 43%nat); (21, EVar 46%nat); (27, EVar 47%nat)]
    [(35%nat, 65537); (36%nat, 259); (37%nat, 2 ^ 18); (38%nat, 2 ^ 63); (39%nat, 2 ^ 16); (40%nat, 2 ^ 32); (41%nat, 29); (42%nat, 30);
     (43%nat, 2 ^ 63); (44%nat, 65537); (45%nat, 2 ^ 18); (46%nat, 2 ^ 63); (47%nat, 2 ^ 63)]
    [str; pl; sn; PB; lbs; pm; arr_get length_code_a (pl - 3); arr_get dist_code_a (256 + D / 2 ^ 7); S + 212; lk; ds_sym_end X; S + 5888; S + 2504]
    X.
  5: (ob_sok_a;
      [> ob_sok_b | ob_sok_b | ob_sok_b | ob_sok_b | ob_sok_b | rg_ap ED GP2 | ob_sok_b
       | idtac | idtac | idtac | idtac | idtac | idtac | idtac | idtac ]).
  12: sto1 MS HdcF.
  11: sto0 MS.
  10: sto0 MS.
  9: sto1 MS Hcode.
  8: sto2 MP Hsn0 Hsn3.
  7: sto2 MP Hsn0 Hsn3.
  6: sto2 MP Hsn0 Hsn3.
  5: sto0 MS.
  4: (ob_fb_a; [> fb_w | fb_w | fb_w | fb_w ]).
  3: ob_vb.
  2: ob_pins.
  1: (ob_sc_a;
      [> sc_rd | sc_rd | sc_rd | sc_rd | sc_rd | sc_ap ED A15 | sc_ap ED RP2 | sc_ap ED GS2 | sc_rod | sc_ap ED A15
       | sc_ar | sc_rdn | sc_ar | sc_ar | sc_ap ED A15 | sc_ar | sc_rd | sc_ap ED GS2 | sc_ap ED RP2 | sc_ap ED RS2
       | sc_dcf ED HRT D m | sc_ar | sc_ap ED A15 | sc_ar | sc_rdn | sc_rd ]).
  d_finA HDI Hms HRG HR Hfr X str pl sn pm D (arr_get dist_code_a (256 + D / 2 ^ 7)) Elbs Elen.
  split.
  1: (lazymatch goal with H : DeflSlow6_1pE.DI _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end;
      unfold dist_st; rewrite Elbs; unfold sdist, sdist_D, d_code; subst str pl sn pm D; cbn [set_tree_fc tree_fc]; dsred).
  1: stp1.
  2: stl_g Elen.
  1: stp1.
  2: stl Elen.
  1: stp1.
  2: stl Elen.
  1: st_peel ltac:(first [rewrite Elen | rewrite (proj2 (Z.ltb_lt _ _)) by lia | rewrite (proj2 (Z.ltb_ge _ _)) by lia | rewrite Z.shiftr_div_pow2 by lia]).
  d_finB2 HDI Hms HRG HR Hfr X str pl sn pm D (arr_get dist_code_a (256 + D / 2 ^ 7)) Elbs Elen.
  d_finB3 HDI Hms HRG HR Hfr X str pl sn pm D (arr_get dist_code_a (256 + D / 2 ^ 7)) Elbs Elen.
Qed.

Lemma dist_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> PLR regs X ->
  3 <= ds_prev_length X <= 258 -> 0 <= ds_strstart X <= 2 * ws -> 0 <= ds_prev_match X < 2 ^ 32 ->
  0 <= ds_lookahead X <= 2 * ws -> 3 <= ds_strstart X + ds_lookahead X -> ds_prev_length X - 1 <= ds_lookahead X ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * lbs -> 0 <= ds_sym_end X < 2 ^ 18 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc X) i < 65536) ->
  sdist_D X < 32768 ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_slow + 0x1e0)) : word) m s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate_slow + 0x2f8)) : word) M s6p_rom)
    /\ DI m1 M (dist_st X)
    /\ HREGS R
    /\ ILS R (ds_strstart X + 1) (ds_strstart X + ds_lookahead X - 3) (ds_prev_length X - 3) (ds_sym_next X + 3) (ds_sym_end X)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG HPL Hpl Hstr Hpm Hlk Hsl3 Hpl1 Hsn0 Hsn3 Hse Hfc Hfd HDlt.
  destruct (Z_lt_le_dec (sdist_D X) 256) as [Hn|Hf].
  - exact (dist_blk_near _ _ _ _ _ _ _ _ _ HH regs m1 m X HDI HRG HPL Hpl Hstr Hpm Hlk Hsl3 Hpl1 Hsn0 Hsn3 Hse Hfc Hfd HDlt Hn).
  - exact (dist_blk_far regs m1 m X HDI HRG HPL Hpl Hstr Hpm Hlk Hsl3 Hpl1 Hsn0 Hsn3 Hse Hfc Hfd HDlt Hf).
Qed.

End Walk.
End FXG.
