(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import DeflSlow6_1pE DeflSlow6_2pE DeflSlow6_3pE DeflSlow6_4pE DeflSlow6_5pE DeflSlow6_5bpE DeflSlow6_6pE DeflSlow6_7pE DeflSlow6_MpE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel RefDeflStored2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p Callee6p TreesRod6p TreesApi6p TrStored6p TrFlushBits6p DeflBlkApi6p DeflKit6pE DeflStored6p_1E DeflStoredCall6pE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import DeflBlkApi6pE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.    
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.    
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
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
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 160).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p.
Local Abbreviation DI := (DeflKit6pE.DI ROM mem S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation BRm := (BR DPSImg.psegsS AddrPS.d_static_l_desc AddrPS.d_static_d_desc AddrPS.d_static_bl_desc (DeflKit6pE.Fd S p zp ds sp DSTORED_FRAME6p) mem S p PBL).
Local Abbreviation RZ := (DeflKit6pE.RZ ROM mem S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation GD := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.GD S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation GDo := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.GDo S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation DI_eqst := (DeflKit6pE.DI_eqst ROM mem S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).

Let HL : ZRH6p DSTORED_FRAME6p mem S sp p (zin0 zp) ds := ZRH6pE_L _ _ _ _ _ _ _ (dsh_L _ _ _ _ _ _ _ _ _ _ _ HH).
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6p ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

 
 
 

Local Abbreviation USEDX := (szwrap 32 (cs_avail_in (ds_strm ds))).
Local Abbreviation MINB := (wrap32 (MIN (ds_pending_buf_size ds - 5) (ds_w_size ds))).
Local Abbreviation NZF := (if flush =? 0 then 0 else 1).   
Local Abbreviation F4 := (if flush =? 4 then 1 else 0).   
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_1E.HREGS S sp).
Local Abbreviation HREGS_via3 := (DeflStored6p_1E.HREGS_via S sp).
Local Abbreviation FRM := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_1E.FRM ds flush sp).
Local Abbreviation FRM_keep := (DeflStored6p_1E.FRM_keep ROM mem S p zp ds flush ra sp HH).
Hypothesis HMB : 0 <= MINB < 32769.
Lemma NZF_rng : 0 <= NZF < 2.
Proof using HMB. destruct (flush =? 0); lia. Qed.
Lemma F4_rng : 0 <= F4 < 2.
Proof using HMB. destruct (flush =? 4); lia. Qed.



Definition HREGSF (R : bvmap 5 word) : Prop :=
  getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 24 = zw 65535 /\ getr R 25 = zw 65534 /\ getr R 26 = zw (S + 5928).

Lemma HREGSF_via : forall R R' L,
  HREGSF R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  forallb (fun r : reg => negb (reg_in r L)) [8; 2; 24; 25; 26]%bv = true ->
  HREGSF R'.
Proof using .
  intros R R' L (A8 & A2 & A24 & A25 & A26) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X8 & X2 & X24 & X25 & X26 & _).
  unfold HREGSF. rewrite !Hfr by assumption.
  repeat split; assumption.
Qed.

Lemma HREGS_F : forall R, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_2E.FXG.Walk.HREGS R -> HREGSF R.
Proof using . intros R (A8 & A2 & _ & A24 & A25 & A26). repeat split; assumption. Qed.

Lemma HREGS_of_F : forall R, HREGSF R -> getr R 23 = zw (S + 5928) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_2E.FXG.Walk.HREGS R.
Proof using . intros R (A8 & A2 & A24 & A25 & A26) A23. repeat split; assumption. Qed.

Definition HPINSF : list (Z * expr) :=
  [(8, EVar 32%nat); (2, EVar 33%nat); (24, ELit 65535); (25, ELit 65534); (26, EAdd (EVar 32%nat) (ELit 5928))].

Local Ltac unhide H := unfold hidden in H.
Local Ltac norm_sx H := rewrite ?le_bytes_sx32 in H.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via3 _ _ _ HRG Hfr); reflexivity.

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
            | apply even_plus_shl1; [assumption | lia | nf; lia]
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
  let vb := eval vm_compute in (dsVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPSImg.psegsS dsCp fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINS fuel dirs rds pinsx vbx pvx X.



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
Local Ltac run_genO base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dsVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex_open DPSImg.psegsS dsCp fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end.
Local Ltac runO fuel dirs rds pinsx vbx pvx X := run_genO HPINS fuel dirs rds pinsx vbx pvx X.
Local Ltac runTO fuel dirs rds pinsx vbx pvx X := run_genO HPINST fuel dirs rds pinsx vbx pvx X.
 
Local Ltac side_left :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
 
Local Ltac runF fuel dirs rds pinsx vbx pvx X := run_gen HPINSF fuel dirs rds pinsx vbx pvx X.
Local Ltac hregsf_via HRG Hfr := apply (HREGSF_via _ _ _ HRG Hfr); reflexivity.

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
  let UO := fresh "UO" in pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO;
  let UHD := fresh "UHD" in let UPV := fresh "UPV" in let UW := fresh "UW" in
  pose proof (zrh_HD _ _ _ _ _ _ _ HL) as UHD; pose proof (zrh_PV _ _ _ _ _ _ _ HL) as UPV; pose proof (zrh_W _ _ _ _ _ _ _ HL) as UW;
  unfold DSTORED_FRAME6p in Hsp, MF.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd zin0 zp_in zp_out] in H; unfold ds6p_SIZE, zsl_SIZE, DSTORED_FRAME6p, DSTORED_FR6p in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P23 := fresh "P23" in let P24 := fresh "P24" in
  let P25 := fresh "P25" in let P26 := fresh "P26" in
  pose proof HRG as (P8 & P2 & P23 & P24 & P25 & P26);
  pose proof NZF_rng; pose proof F4_rng.
Local Ltac open_hregsF HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P24 := fresh "P24" in
  let P25 := fresh "P25" in let P26 := fresh "P26" in
  pose proof HRG as (P8 & P2 & P24 & P25 & P26);
  pose proof NZF_rng; pose proof F4_rng.

 
Local Ltac open_frm HDI HF :=
  let F := fresh "F" in pose proof (FRM_keep _ _ _ _ HDI HF) as F;
  let F8 := fresh "F8" in let F16 := fresh "F16" in let F24 := fresh "F24" in
  let F32 := fresh "F32" in let F40 := fresh "F40" in let F48 := fresh "F48" in
  destruct F as (F8 & F16 & F24 & F32 & F40 & F48).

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
          | H1 : DeflKit6pE.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_ins_h ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pending ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_match ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_available ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_out ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
              | KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_prev ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_head ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFrame => pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; lia)) as H2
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

Lemma szw_add_l : forall a b, szwrap 32 (szwrap 32 a + b) = szwrap 32 (a + b).
Proof using HMB. intros a b. apply szwrap_of_mod; [lia|]. rewrite Zplus_mod, (szwrap_eqm 32 a) by lia. rewrite <- Zplus_mod. reflexivity. Qed.
Lemma szw_add_r : forall a b, szwrap 32 (a + szwrap 32 b) = szwrap 32 (a + b).
Proof using HMB. intros a b. rewrite (Z.add_comm a), szw_add_l, Z.add_comm. reflexivity. Qed.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite ?szw_add_l, ?szw_add_r; f_equal; f_equal; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.


Local Ltac the_DI := lazymatch goal with H : DeflKit6pE.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6pE.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.
Lemma spb_spb : forall X a b, set_pending_buf (set_pending_buf X a) b = set_pending_buf X b.
Proof using . intros [] a b. reflexivity. Qed.

 
Lemma sh8_64_32 : forall x, (x mod 2 ^ 64 / 2 ^ 8) mod 2 ^ 8 = (x mod 2 ^ 32 / 2 ^ 8) mod 2 ^ 8.
Proof using HMB.
  intros x.
  assert (E : forall k, 16 <= k -> (x mod 2 ^ k / 2 ^ 8) mod 2 ^ 8 = (x / 2 ^ 8) mod 2 ^ 8).
  { intros k Hk. rewrite <- !Z.shiftr_div_pow2 by lia.
    apply Z.bits_inj'. intros i Hi.
    destruct (Z.ltb_spec i 8) as [Hi8|Hi8].
    - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.shiftr_spec by lia. rewrite Z.mod_pow2_bits_low by lia. reflexivity.
    - rewrite !Z.mod_pow2_bits_high by lia. reflexivity. }
  rewrite (E 64), (E 32) by lia. reflexivity.
Qed.

 


 

Lemma b3_blk : forall regs m1 m X len,
  DI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_2E.FXG.Walk.HREGS regs -> getr regs 9 = zw len -> 0 <= len < 65536 -> 4 <= ds_pending X <= PBL ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_stored + 0x1cc)) : word) m s6p_rom) (mkst R ((waddr! AddrPS.f__tr_flush_bits) : word) M s6p_rom)
    /\ DI m1 M (hdr4 X len)
    /\ HREGSF R /\ getr R 10 = zw S /\ getr R 23 = zw strm /\ getr R 19 = zw S
    /\ getr R 1 = ((waddr! (AddrPS.f_deflate_stored + 0x228)) : word) /\ getr R 9 = zw len
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 19; 23]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X len HDI HRG P9 Hl Hp. pose proof (HREGS_F _ HRG) as HRGF. open_di HDI. open_hregs HRG.
  pose proof (ds6p_pending_buf _ _ _ _ Hsc) as C16. pose proof (ds6p_pending _ _ _ _ Hsc) as C40.
  pose proof (ds6p_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (zsl_state DPSImg.psegsS _ _ _ _ _ Zs) as Z56.
  apartF 1%nat 5%nat A15. apartF 5%nat 6%nat A56. pose proof (wf_lbs _ HWF) as Wlbs.
   
  runO 30%nat (@nil bool) [RVal (EVar 35); RVal (EVar 36); RVal (EVar 37); RVal (EVar 32)] [(9, EVar 34%nat)]
    [(34%nat, 65536); (35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 63)]
    [len; PB; ds_pending X; strm] X;
    try lia.
  5: ob_sok_a.
  11: ob_sok_b. 10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b.
  4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a.
  6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
  4: side_left. 3: side_left. 2: side_left. 1: side_left.
  clear_aparts.
  pose proof (sh8_64_32 (Z.lxor len (-1))) as Esh.
  di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
    [KPb (ds_pending X - 4) len; KPb (ds_pending X - 3) (len / 2 ^ 8); KPb (ds_pending X - 2) (Z.lxor len (-1));
     KPb (ds_pending X - 1) (Z.lxor len (-1) mod 2 ^ 32 / 2 ^ 8)].
  ex2. split; [exact Hms|]. split.
  { eq_DI. unfold hdr4. cbv zeta.
    cbn [set_tree_fc tree_fc]; dsred. rewrite !spb_spb, Z.lxor_m1_r, !Z.shiftr_div_pow2, wrap32_mod by lia. reflexivity. }
  split; [hregsf_via HRGF Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

 


 

Lemma fpc_blk : forall regs m1 m X,
  DI m1 m X -> HREGSF regs -> DeflSlow6_6pE.FPR S p 23%bv 19%bv regs ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= ds_pending_out X <= PBL ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_stored + 0x228)) : word) m s6p_rom)
           (mkst R (DeflSlow6_6pE.fpa_pc X ((waddr! (AddrPS.f_deflate_stored + 0x294)) : word) ((waddr! AddrPS.f_memcpy) : word)) m s6p_rom)
    /\ HREGSF R /\ DeflSlow6_6pE.FPR S p 23%bv 19%bv R
    /\ (fp_len X <> 0 ->
        getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (PB + ds_pending_out X)
        /\ getr R 12 = zw (fp_len X) /\ getr R 20 = zw (fp_len X)
        /\ getr R 1 = ((waddr! (AddrPS.f_deflate_stored + 0x24c)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 20]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X HDI HRG (F23 & F19) Hpd Hav Hpo. open_di HDI. open_hregsF HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (ds6p_pending _ _ _ _ Hsc) as C40. pose proof (ds6p_pending_out _ _ _ _ Hsc) as C32.
  pose proof (zsl_avail_out DPSImg.psegsS _ _ _ _ _ Zs) as Z32. pose proof (zsl_next_out DPSImg.psegsS _ _ _ _ _ Zs) as Z24.
  destruct (DeflSlow6_6pE.fp_len_eq X ltac:(lia) ltac:(lia)) as (Efl & Hfl1 & Hfl2).
  unfold DeflSlow6_6pE.fpa_pc. rewrite Efl.
  Local Ltac fpc_fin R Hms HRG HR Hfr :=
    exists R; split; [exact Hms|]; split; [hregsf_via HRG Hfr|];
    split; [unfold DeflSlow6_6pE.FPR; split; reg1 HR Hfr|];
    split; [first [intros Hc; exfalso; lia | intros _; repeat split; reg1 HR Hfr] | fr_weak Hfr].
  Local Ltac fpc_run dirs X :=
    runF 16%nat dirs [RVal (EVar 35); RVal (EVar 36); RVal (EVar 37); RVal (EVar 38)]
      [(23, EVar 34%nat); (19, EVar 32%nat)]
      [(34%nat, 2 ^ 63); (35%nat, 2 ^ 31); (36%nat, 2 ^ 32); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64)]
      [strm; ds_pending X; cs_avail_out (ds_strm X); zp_out zp + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X] X.
   
  destruct (Z.ltb_spec (ds_pending X) (cs_avail_out (ds_strm X))) as [Hlt|Hge].
  - replace (if cs_avail_out (ds_strm X) <? ds_pending X then cs_avail_out (ds_strm X) else ds_pending X)
      with (ds_pending X) by (destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
    + fpc_run [true; true] X. fpc_fin R Hms HRG HR Hfr.
    + fpc_run [true; false] X. fpc_fin R Hms HRG HR Hfr.
  - replace (if cs_avail_out (ds_strm X) <? ds_pending X then cs_avail_out (ds_strm X) else ds_pending X)
      with (cs_avail_out (ds_strm X)) by (destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
    + fpc_run [false; true] X. fpc_fin R Hms HRG HR Hfr.
    + fpc_run [false; false] X. fpc_fin R Hms HRG HR Hfr.
Qed.

 


 

Lemma fpd_blk : forall regs m1 M0 X len,
  DI m1 M0 X -> HREGSF regs -> DeflSlow6_6pE.FPR S p 23%bv 19%bv regs -> getr regs 20 = zw len ->
  0 < len <= ds_pending X -> ds_pending X < 2 ^ 31 -> len <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> 0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_stored + 0x24c)) : word) M0 s6p_rom)
           (mkst R ((waddr! (AddrPS.f_deflate_stored + 0x294)) : word) (DeflSlow6_6pE.fp_tower S p zp M0 X len) s6p_rom)
    /\ HREGSF R /\ DeflSlow6_6pE.FPR S p 23%bv 19%bv R
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 M0 X len HDI HRG (F23 & F19) Q20 Hlen Hpd Hav Hpo0 Hpo1 Htot. open_di HDI. open_hregsF HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (ds6p_pending _ _ _ _ Hsc) as C40. pose proof (ds6p_pending_out _ _ _ _ Hsc) as C32. pose proof (ds6p_pending_buf _ _ _ _ Hsc) as C16.
  pose proof (zsl_avail_out DPSImg.psegsS _ _ _ _ _ Zs) as Z32. pose proof (zsl_next_out DPSImg.psegsS _ _ _ _ _ Zs) as Z24.
  pose proof (zsl_total_out DPSImg.psegsS _ _ _ _ _ Zs) as Z40.
  apartF 1%nat 6%nat A16.
  unfold DeflSlow6_6pE.fp_tower.
  Local Ltac fpd_fin R Hms HRG HR Hfr :=
    rewrite ?le_bytes_sx32 in Hms;
    exists R; split; [exact Hms|]; split; [hregsf_via HRG Hfr|]; split; [unfold DeflSlow6_6pE.FPR; split; reg1 HR Hfr | fr_weak Hfr].
   
  Local Ltac fpd_run dirs X len :=
    runF 24%nat dirs [RVal (EVar 36); RVal (EVar 38); RVal (EVar 39); RVal (EVar 37); RVal (EVar 40); RVal (EVar 41)]
      [(23, EVar 34%nat); (19, EVar 32%nat); (20, EVar 35%nat)]
      [(34%nat, 2 ^ 63); (35%nat, 2 ^ 31); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64); (38%nat, 2 ^ 32); (39%nat, 2 ^ 64); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63)]
      [strm; len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X); cs_total_out (ds_strm X); ds_pending X; PB] X.
  destruct (Z.eqb_spec (ds_pending X - len) 0) as [Hz|Hnz].
  - fpd_run [false] X len. fpd_fin R Hms HRG HR Hfr.
  - fpd_run [true] X len. fpd_fin R Hms HRG HR Hfr.
Qed.

 


 

Definition b4z_pc (len : Z) : word :=
  if len =? 0 then ((waddr! (AddrPS.f_deflate_stored + 0x100)) : word) else ((waddr! (AddrPS.f_deflate_stored + 0x30c)) : word).

Lemma b4_zero : forall regs m1 m X len,
  DI m1 m X -> HREGSF regs -> getr regs 22 = zw (ds_strstart X) -> getr regs 27 = zw (ds_block_start X) ->
  getr regs 9 = zw len -> 0 <= len < 65536 ->
  ds_strstart X = ds_block_start X ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_stored + 0x294)) : word) m s6p_rom) (mkst R (b4z_pc len) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_2E.FXG.Walk.HREGS R /\ getr R 9 = zw len /\ (forall r : reg, reg_in r [23]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X len HDI HRG P22 P27 P9 Hl E. open_di HDI. open_hregsF HRG. rewrite E in P22.
  unfold b4z_pc.
  Local Ltac b4z_fin HRG Hms HR Hfr :=
    ex1; split; [exact Hms|]; split; [apply HREGS_of_F; [hregsf_via HRG Hfr | reg1 HR Hfr]|];
    split; [reg1 HR Hfr | fr_weak Hfr].
  destruct (Z.eqb_spec len 0) as [T|T].
  - runF 6%nat [false; false] NoReads [(22, EVar 34%nat); (27, EVar 34%nat); (9, EVar 35%nat)] [(35%nat, 65536)]
      [ds_block_start X; len] X.
    b4z_fin HRG Hms HR Hfr.
  - runF 6%nat [false; true] NoReads [(22, EVar 34%nat); (27, EVar 34%nat); (9, EVar 35%nat)] [(35%nat, 65536)]
      [ds_block_start X; len] X.
    b4z_fin HRG Hms HR Hfr.
Qed.

 
 
 

Definition b4_L (len left : Z) : Z := if len <? left then len else left.

Lemma b4_ne : forall regs m1 m X,
  DI m1 m X -> HREGSF regs -> getr regs 22 = zw (ds_strstart X) -> getr regs 27 = zw (ds_block_start X) ->
  0 <= ds_block_start X < ds_strstart X -> ds_strstart X < 2 ^ 31 ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_stored + 0x294)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrPS.f_deflate_stored + 0x2a4)) : word) m s6p_rom)
    /\ HREGSF R /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X HDI HRG P22 P27 Hbs Hss. open_di HDI. open_hregsF HRG.
  runF 4%nat [true] NoReads [(22, EVar 34%nat); (27, EVar 35%nat)] [(34%nat, 2 ^ 31); (35%nat, 2 ^ 31)]
    [ds_strstart X; ds_block_start X] X.
  ex1. split; [exact Hms|]. split; [hregsf_via HRG Hfr | fr_weak Hfr].
Qed.

 
Lemma b4_cp : forall regs m1 m X len,
  DI m1 m X -> HREGSF regs -> getr regs 9 = zw len -> getr regs 21 = zw (ds_strstart X - ds_block_start X) ->
  0 <= len < 65536 -> 0 <= ds_block_start X < ds_strstart X -> ds_strstart X < 2 ^ 31 ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_stored + 0x2a4)) : word) m s6p_rom) (mkst R ((waddr! AddrPS.f_memcpy) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_2E.FXG.Walk.HREGS R /\ getr R 9 = zw len
    /\ getr R 19 = zw (b4_L len (ds_strstart X - ds_block_start X))
    /\ getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (W + ds_block_start X)
    /\ getr R 12 = zw (b4_L len (ds_strstart X - ds_block_start X)) /\ getr R 1 = ((waddr! (AddrPS.f_deflate_stored + 0x2d0)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 19; 23]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X len HDI HRG P9 P21 Hl Hbs Hss. open_di HDI. open_hregsF HRG.
  pose proof (ds6p_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (ds6p_window _ _ _ _ Hsc) as C96. pose proof (ds6p_block_start _ _ _ _ Hsc) as C152.
  pose proof (zsl_next_out DPSImg.psegsS _ _ _ _ _ Zs) as C24. pose proof (DeflSlow6_1pE.wf_wsz _ HWF) as Wws.
  Local Ltac b4p_run dirs len X :=
    runF 16%nat dirs [RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (EVar 39)]
      [(9, EVar 34%nat); (21, EVar 35%nat)]
      [(34%nat, 65536); (35%nat, 2 ^ 31); (36%nat, 2 ^ 31); (37%nat, 2 ^ 63); (38%nat, 2 ^ 63); (39%nat, 2 ^ 63 + 1)]
      [len; ds_strstart X - ds_block_start X; ds_block_start X; strm; W; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))] X.
  Local Ltac b4p_fin HRG Hms HR Hfr :=
    ex1; split; [exact Hms|]; split; [apply HREGS_of_F; [hregsf_via HRG Hfr | reg1 HR Hfr]|];
    repeat (split; [reg1 HR Hfr|]); fr_weak Hfr.
   
  destruct (Z.ltb_spec len (ds_strstart X - ds_block_start X)) as [T|T].
  - assert (EL : b4_L len (ds_strstart X - ds_block_start X) = len)
      by (unfold b4_L; destruct (Z.ltb_spec len (ds_strstart X - ds_block_start X)); lia).
    rewrite EL. b4p_run [true] len X. b4p_fin HRG Hms HR Hfr.
  - assert (EL : b4_L len (ds_strstart X - ds_block_start X) = ds_strstart X - ds_block_start X)
      by (unfold b4_L; destruct (Z.ltb_spec len (ds_strstart X - ds_block_start X)); lia).
    rewrite EL. b4p_run [false] len X. b4p_fin HRG Hms HR Hfr.
Qed.

Lemma b4_copy : forall regs m1 m X len,
  DI m1 m X -> HREGSF regs -> getr regs 9 = zw len -> getr regs 21 = zw (ds_strstart X - ds_block_start X) ->
  getr regs 22 = zw (ds_strstart X) -> getr regs 27 = zw (ds_block_start X) ->
  0 <= len < 65536 -> 0 <= ds_block_start X < ds_strstart X -> ds_strstart X < 2 ^ 31 ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_stored + 0x294)) : word) m s6p_rom) (mkst R ((waddr! AddrPS.f_memcpy) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_2E.FXG.Walk.HREGS R /\ getr R 9 = zw len
    /\ getr R 19 = zw (b4_L len (ds_strstart X - ds_block_start X))
    /\ getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (W + ds_block_start X)
    /\ getr R 12 = zw (b4_L len (ds_strstart X - ds_block_start X)) /\ getr R 1 = ((waddr! (AddrPS.f_deflate_stored + 0x2d0)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 19; 23]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X len HDI HRG P9 P21 P22 P27 Hl Hbs Hss.
  destruct (b4_ne regs m1 m X HDI HRG P22 P27 Hbs Hss) as (R1 & Hms1 & HRG1 & Hfr1).
  destruct (b4_cp R1 m1 m X len HDI HRG1 ltac:(rewrite (Hfr1 9%bv eq_refl); exact P9)
              ltac:(rewrite (Hfr1 21%bv eq_refl); exact P21) Hl Hbs Hss)
    as (R2 & Hms2 & HRG2 & A9 & A19 & A10 & A11 & A12 & A1 & Hfr2).
  exists R2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
  do 7 (split; [assumption|]).
  intros r Hr. rewrite (Hfr2 r Hr). apply Hfr1. reflexivity.
Qed.

 


 

Definition b5_pc (len L : Z) : word :=
  if len - L =? 0 then ((waddr! (AddrPS.f_deflate_stored + 0x100)) : word) else ((waddr! (AddrPS.f_deflate_stored + 0x30c)) : word).

Lemma b5_blk : forall regs m1 m X len L,
  DI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_2E.FXG.Walk.HREGS regs -> getr regs 9 = zw len -> getr regs 19 = zw L ->
  0 <= L <= len -> len < 65536 -> L <= cs_avail_out (ds_strm X) -> 0 <= ds_block_start X -> ds_block_start X + L <= 2 * ws ->
  0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_stored + 0x2d0)) : word)
                      (wbytes m (zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))))
                              (fbytes (arr_get (ds_window X)) (ds_block_start X) (Z.to_nat L))) s6p_rom)
           (mkst R (b5_pc len L) M s6p_rom)
    /\ DI m1 M (awpost X L)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_2E.FXG.Walk.HREGS R /\ getr R 9 = zw (len - L)
    /\ (forall r : reg, reg_in r [9; 10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X len L HDI HRG P9 P19 HL0 Hl Hla Hbs0 Hbs1 Htot. open_di HDI. open_hregs HRG.
  pose proof (ds6p_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0. pose proof (ds6p_block_start _ _ _ _ Hsc) as C152.
  pose proof (zsl_next_out DPSImg.psegsS _ _ _ _ _ Zs) as C24. pose proof (zsl_avail_out DPSImg.psegsS _ _ _ _ _ Zs) as C32.
  pose proof (zsl_total_out DPSImg.psegsS _ _ _ _ _ Zs) as C40. pose proof (DeflSlow6_1pE.wf_wsz _ HWF) as Wws. pose proof (wf_ao _ HWF) as Wao.
  apartF 1%nat 7%nat A17. apartF 6%nat 7%nat A67. apartF 1%nat 6%nat A16.
  pose proof (fbytes_length (arr_get (ds_window X)) (Z.to_nat L) (ds_block_start X)) as Lbw.
  pose proof (cell_write_other DPSImg.psegsS m S 8 strm (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))
                (fbytes (arr_get (ds_window X)) (ds_block_start X) (Z.to_nat L)) C0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as D0.
  pose proof (cell_write_other DPSImg.psegsS m (strm + 24) 8 _ (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))
                (fbytes (arr_get (ds_window X)) (ds_block_start X) (Z.to_nat L)) C24 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as D24.
  pose proof (cell_write_other DPSImg.psegsS m (strm + 32) 4 _ (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))
                (fbytes (arr_get (ds_window X)) (ds_block_start X) (Z.to_nat L)) C32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as D32.
  pose proof (cell_write_other DPSImg.psegsS m (strm + 40) 8 _ (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))
                (fbytes (arr_get (ds_window X)) (ds_block_start X) (Z.to_nat L)) C40 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as D40.
  pose proof (cell_write_other DPSImg.psegsS m (S + 152) 8 _ (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))
                (fbytes (arr_get (ds_window X)) (ds_block_start X) (Z.to_nat L)) C152 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as D152.
  pose proof (fun x Hx => wbytes_grows (fbytes (arr_get (ds_window X)) (ds_block_start X) (Z.to_nat L)) m
                            (zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))) _ (MS x Hx)) as MS0.
  pose proof (fun x Hx => wbytes_grows (fbytes (arr_get (ds_window X)) (ds_block_start X) (Z.to_nat L)) m
                            (zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))) _ (MZm x Hx)) as MZ0.
  cbv beta in MS0, MZ0. clear C0 C24 C32 C40 C152.
  pose proof (DeflStoredCall6pE.aw_finishP ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH m1 m X (Z.to_nat L)
                (cs_total_out (ds_strm X) + L) HDI) as HA.
  cbv zeta in HA. rewrite !Z2Nat.id in HA by lia.
  specialize (HA ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) eq_refl).
  remember (wbytes m (zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))) (fbytes (arr_get (ds_window X)) (ds_block_start X) (Z.to_nat L)))
    as M0 eqn:EM0.
  unfold b5_pc.
  Local Ltac b5_run dirs len L X :=
    run 24%nat dirs
      [RVal (EVar 36); RVal (EVar 40); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
      [(9, EVar 34%nat); (19, EVar 35%nat)]
      [(34%nat, 65536); (35%nat, 65536); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63 + 1); (38%nat, 2 ^ 32); (39%nat, 2 ^ 64); (40%nat, 2 ^ 31)]
      [len; L; strm; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); cs_avail_out (ds_strm X); cs_total_out (ds_strm X);
       ds_block_start X] X.
  Local Ltac b5_fin HA HRG Hms HR Hfr M0 :=
    rewrite DeflSlow6_2pE.le_bytes_sx32 in Hms; subst M0;
    ex2; split; [exact Hms|]; split; [exact HA|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr.
  destruct (Z.eqb_spec (len - L) 0) as [T|T].
  - b5_run [true] len L X. b5_fin HA HRG Hms HR Hfr M0.
  - b5_run [false] len L X. b5_fin HA HRG Hms HR Hfr M0.
Qed.

 


 

Definition b8_pc (last : Z) : word :=
  if last =? 0 then ((waddr! (AddrPS.f_deflate_stored + 0x104)) : word) else ((waddr! (AddrPS.f_deflate_stored + 0x374)) : word).

Lemma b8_blk : forall regs m1 m X last,
  DI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_2E.FXG.Walk.HREGS regs -> getr regs 18 = zw last -> 0 <= last <= 1 ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_stored + 0x100)) : word) m s6p_rom) (mkst R (b8_pc last) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_2E.FXG.Walk.HREGS R /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X last HDI HRG P18 Hl. open_di HDI. open_hregs HRG.
  unfold b8_pc. destruct (Z.eqb_spec last 0) as [T|T].
  - run 4%nat [false] NoReads [(18, EVar 34%nat)] [(34%nat, 2)] [last] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
  - run 4%nat [true] NoReads [(18, EVar 34%nat)] [(34%nat, 2)] [last] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

Lemma b8b_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_2E.FXG.Walk.HREGS regs ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_stored + 0x374)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrPS.f_deflate_stored + 0x37c)) : word) (wbytes m (zw (SP + 16)) (Z_to_le_bytes 8 0)) s6p_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_2E.FXG.Walk.HREGS R /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X HDI HRG. open_di HDI. open_hregs HRG.
  pose proof (ds6p_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  run 4%nat NoDirs [RVal (EVar 34)] NoPins [(34%nat, 2 ^ 63)] [strm] X.
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

End Walk.
End FXG.
