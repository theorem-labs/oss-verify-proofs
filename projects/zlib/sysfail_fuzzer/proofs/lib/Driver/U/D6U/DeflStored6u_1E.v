(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_3_free DeflSlow6_4_free DeflSlow6_5_free DeflSlow6_5b_free DeflSlow6_6_free DeflSlow6_7_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflBlkApi6uE DeflKit6u DeflKit6uE.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflStored6u_1.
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
Local Abbreviation SP := (sp - 112).
Hypothesis HH : DKHE ROM mem S p zp ds flush ra sp DSTORED_FRAME6u DSTORED_FR6u.
Local Abbreviation DIE := (DeflKit6uE.DIE ROM mem S p zp ds sp DSTORED_FRAME6u DSTORED_FR6u).
Local Abbreviation BRm := (BR s6u_segs AddrUS.d_static_l_desc AddrUS.d_static_d_desc AddrUS.d_static_bl_desc (DeflKit6uE.FdE S p zp ds sp DSTORED_FRAME6u) mem S p PBL).
Local Abbreviation RZE := (DeflKit6uE.RZE ROM mem S p zp ds sp DSTORED_FRAME6u DSTORED_FR6u).
Local Abbreviation GDE := (DeflKit6uE.GDE S p zp ds sp DSTORED_FRAME6u DSTORED_FR6u).
Local Abbreviation GDoE := (DeflKit6uE.GDoE S p zp ds sp DSTORED_FRAME6u DSTORED_FR6u).
Local Abbreviation DI_eqstE := (DeflKit6uE.DI_eqstE ROM mem S p zp ds sp DSTORED_FRAME6u DSTORED_FR6u).

Let HL : ZRH6uE DSTORED_FRAME6u mem S sp p zp ds := dsh_LE _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wfE _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_romlE _ _ _ _ _ _ _ _ _ _ _ HH.

 


 

Local Abbreviation USEDX := (szwrap 32 (cs_avail_in (ds_strm ds))).
Local Abbreviation MINB := (wrap32 (MIN (ds_pending_buf_size ds - 5) (ds_w_size ds))).
Local Abbreviation NZF := (if flush =? 0 then 0 else 1).   
Local Abbreviation F4 := (if flush =? 4 then 1 else 0).   

Definition HREGSE (R : bvmap 5 word) : Prop :=
  getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 21 = zw (S + 5928) /\ getr R 22 = zw F4
  /\ getr R 23 = zw USEDX /\ getr R 24 = zw MINB /\ getr R 25 = zw NZF /\ getr R 26 = zw 65535 /\ getr R 27 = zw 65534.

Lemma HREGS_viaE : forall R R' L,
  HREGSE R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  forallb (fun r : reg => negb (reg_in r L)) [8; 2; 21; 22; 23; 24; 25; 26; 27]%bv = true ->
  HREGSE R'.
Proof.
  intros R R' L (A8 & A2 & A21 & A22 & A23 & A24 & A25 & A26 & A27) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X8 & X2 & X21 & X22 & X23 & X24 & X25 & X26 & X27 & _).
  unfold HREGSE. rewrite !Hfr by assumption.
  repeat split; assumption.
Qed.

Local Abbreviation HREGS_via3 := HREGS_viaE.

 
Hypothesis HMB : 0 <= MINB < 32769.
Lemma NZF_rngE : 0 <= NZF < 2.
Proof. destruct (flush =? 0); lia. Qed.
Lemma F4_rngE : 0 <= F4 < 2.
Proof. destruct (flush =? 4); lia. Qed.



Definition HPINSE : list (Z * expr) :=
  [(8, EVar 32%nat); (2, EVar 33%nat); (21, EAdd (EVar 32%nat) (ELit 5928)); (22, EVar 38%nat);
   (23, EVar 35%nat); (24, EVar 36%nat); (25, EVar 37%nat); (26, ELit 65535); (27, ELit 65534)].

Definition dsVBE : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (36%nat, 32769); (37%nat, 2); (38%nat, 2)].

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
      eapply (length_code_read R6u s6u_segs m trod_ok6u ltac:(eassumption) i a); first [reflexivity | cbn [tr_length_code R6u]; lia]
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get dist_code_a ?i =>
      eapply (dist_code_read R6u s6u_segs m trod_ok6u ltac:(eassumption) i a); first [reflexivity | cbn [tr_dist_code R6u]; lia]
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
  let vb := eval vm_compute in (dsVBE ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: USEDX :: MINB :: NZF :: F4 :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dsCu fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINSE fuel dirs rds pinsx vbx pvx X.


Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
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
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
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
 
Local Ltac ob_tail :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac ob_sc :=
  (unfold scs_denot;
   repeat first [ apply Forall_nil | apply Forall_cons ];
   symex_cbn; symex_auto); ob_tail.
Local Ltac ob_pins :=
  (cbn [pins_ok];
   repeat match goal with
          | |- context [reg_of_nat (Z.to_nat ?z)] =>
              let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
              change (reg_of_nat (Z.to_nat z)) with n
          end;
   symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
Local Ltac ob_vb :=
  (cbn [vb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
Local Ltac ob_fb :=
  (cbn [fb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I;
   try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto); ob_tail.
Local Ltac ob_sok :=
  (cbn [rg_goals];
   repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.


Local Ltac ob_sc_pre := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac ob_sc_one := (symex_cbn; symex_auto); ob_tail.
Local Ltac ob_sok_pre := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end.
Local Ltac ob_sok_one :=
  (try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
Local Ltac ob_fb_pre := cbn [fb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac ob_fb_one :=
  (try exact I;
   try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto); ob_tail.


Local Ltac run_gen_open base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dsVBE ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: USEDX :: MINB :: NZF :: F4 :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs dsCu fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac run_open fuel dirs rds pinsx vbx pvx X := run_gen_open HPINSE fuel dirs rds pinsx vbx pvx X.
Local Ltac runT fuel dirs rds pinsx vbx pvx X := run_gen HPINST fuel dirs rds pinsx vbx pvx X.

Local Ltac open_di HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped in MF;
  let HRT := fresh "HRT" in let HGOT := fresh "HGOT" in pose proof (proj1 HRC) as HRT; pose proof (proj2 HRC) as HGOT; unfold got6u_clear in HGOT;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (region_factsE _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let RODS := fresh "RODS" in pose proof (mapped_rod_apart R6u s6u_segs _ S 5968 trod_ok6u HRT MS ltac:(lia) ltac:(lia)) as RODS;
  let RODP := fresh "RODP" in pose proof (mapped_rod_apart R6u s6u_segs _ (p_pending_buf p) PBL trod_ok6u HRT MP ltac:(lia) ltac:(pose proof (wf_lbs _ HWF); lia)) as RODP;
  cbn [tr_lo tr_hi tr_sdesc R6u] in RODS, RODP; apply hide in RODS; apply hide in RODP;
  let Hfl := fresh "Hfl" in pose proof (dsh_flushE _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MWm := fresh "MWm" in let MPm := fresh "MPm" in let MHm := fresh "MHm" in let MZm := fresh "MZm" in
  let T := fresh "T" in
  pose proof (mapped_iE _ _ _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MWm; cbv beta in MWm; clear T;
  pose proof (mapped_iE _ _ _ _ _ _ _ _ _ _ _ HH 3 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MPm; cbv beta in MPm; clear T;
  pose proof (mapped_iE _ _ _ _ _ _ _ _ _ _ _ HH 4 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T;
  pose proof (mapped_iE _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  let US8 := fresh "US8" in let US1 := fresh "US1" in let UST1 := fresh "UST1" in let UST8 := fresh "UST8" in
  let UPB1 := fresh "UPB1" in let UO := fresh "UO" in let UHD2 := fresh "UHD2" in let UPV2 := fresh "UPV2" in let UI := fresh "UI" in
  pose proof (zrh_S8E _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_S1E _ _ _ _ _ _ _ HL) as US1;
  pose proof (zrh_strm1E _ _ _ _ _ _ _ HL) as UST1; pose proof (zrh_strm8E _ _ _ _ _ _ _ HL) as UST8;
  pose proof (zrh_PB1E _ _ _ _ _ _ _ HL) as UPB1; pose proof (zrh_OE _ _ _ _ _ _ _ HL) as UO;
  pose proof (zrh_HD2E _ _ _ _ _ _ _ HL) as UHD2; pose proof (zrh_PV2E _ _ _ _ _ _ _ HL) as UPV2; pose proof (zrh_ilenE _ _ _ _ _ _ _ HL) as UI;
  let UHD := fresh "UHD" in let UPV := fresh "UPV" in let UW := fresh "UW" in
  pose proof (zrh_HDE _ _ _ _ _ _ _ HL) as UHD; pose proof (zrh_PVE _ _ _ _ _ _ _ HL) as UPV; pose proof (zrh_WE _ _ _ _ _ _ _ HL) as UW;
  unfold DSTORED_FRAME6u in Hsp, MF.

Local Ltac apartFE i j H :=
  pose proof (apart_ijE _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, ZRF in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE, DSTORED_FRAME6u, DSTORED_FR6u in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P22 := fresh "P22" in let P23 := fresh "P23" in
  let P24 := fresh "P24" in let P25 := fresh "P25" in let P26 := fresh "P26" in let P27 := fresh "P27" in
  pose proof HRG as (P8 & P2 & P9 & P22 & P23 & P24 & P25 & P26 & P27);
  pose proof NZF_rngE; pose proof F4_rngE.

Ltac mod_normE :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].

Ltac mod_leafE := first [ reflexivity | lia | progress f_equal; mod_leafE ].

Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_normE; mod_leafE ].

Ltac di_fwd_recE HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_recE HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6uE.DIE _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_ins_hE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_startE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_lengthE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstartE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookaheadE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insertE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_nextE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pendingE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_lengthE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_matchE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_availableE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_outE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pbE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fcE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
              | KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_prevE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_headE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFrame => pose proof (DI_st_frameE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Ltac di_fwdE HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_recE HDI M ksr.

Ltac clear_apartsE := repeat match goal with H : _ \/ _ |- _ => clear H end.

Ltac st_leafE extra := first [ reflexivity | lia | progress extra; st_leafE extra | rewrite (szwrap_small 32) by lia; st_leafE extra | progress f_equal; st_leafE extra ].
Ltac st_peelE extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peelE extra | st_leafE extra]
  end.
Ltac st_closeE extra := cbn [set_tree_fc tree_fc]; dsred; st_peelE extra.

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
  pose proof (region_factsE _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in
  destruct RF as (Hsp & HS & _); unfold DSTORED_FRAME6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flushE _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.

Local Ltac the_DI := lazymatch goal with H : DeflKit6uE.DIE _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6uE.DIE _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqstE; [exact H|] end.
 
Lemma ds6u_pbsE : forall mem S p ds, ds6u_scalars mem S p ds -> cell s6u_segs mem (S + 24) 8 (ds_pending_buf_size ds).
Proof. intros mem0 S0 p0 ds0 H. exact (fields_nth s6u_segs mem0 S0 _ _ 3 24 8%nat _ H eq_refl eq_refl). Qed.
Lemma ds6u_matchesE : forall mem S p ds, ds6u_scalars mem S p ds -> cell s6u_segs mem (S + 5928) 4 (ds_matches ds).
Proof. intros mem0 S0 p0 ds0 H. exact (fields_nth s6u_segs mem0 S0 _ _ 54 5928 4%nat _ H eq_refl eq_refl). Qed.
Lemma ds6u_bi_validE : forall mem S p ds, ds6u_scalars mem S p ds -> cell s6u_segs mem (S + 5940) 4 (ds_bi_valid ds).
Proof. exact (dsl_bi_valid s6u_segs AddrUS.d_static_l_desc AddrUS.d_static_d_desc AddrUS.d_static_bl_desc). Qed.
Lemma ds6u_high_waterE : forall mem S p ds, ds6u_scalars mem S p ds -> cell s6u_segs mem (S + 5952) 8 (ds_high_water ds).
Proof. exact (dsl_high_water s6u_segs AddrUS.d_static_l_desc AddrUS.d_static_d_desc AddrUS.d_static_bl_desc). Qed.
Lemma ds6u_window_sizeE : forall mem S p ds, ds6u_scalars mem S p ds -> cell s6u_segs mem (S + 104) 8 (ds_window_size ds).
Proof. exact (dsl_window_size s6u_segs AddrUS.d_static_l_desc AddrUS.d_static_d_desc AddrUS.d_static_bl_desc). Qed.

 


 

Definition lh_haveE (X : deflate_state) : Z := (ds_bi_valid X + 42) / 8.
Definition lh_pcE (X : deflate_state) : word :=
  if cs_avail_out (ds_strm X) <? lh_haveE X then ((waddr! (AddrUS.f_deflate_stored + 0x370)) : word)
  else ((waddr! (AddrUS.f_deflate_stored + 0xd0)) : word).

Lemma szw_subE : forall a b, szwrap 32 (szwrap 32 a - b) = szwrap 32 (a - b).
Proof. intros a b. apply szwrap_of_mod; [lia|]. rewrite Zminus_mod, (szwrap_eqm 32 a) by lia. rewrite <- Zminus_mod. reflexivity. Qed.

 
Local Ltac u64_side :=
  try change (2 ^ 3) with 8; rewrite ?szw_subE; repeat (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMem.szwrap32_u64 by lia);
  repeat match goal with |- context [?a <? 2 ^ 31] => destruct (Z.ltb_spec a (2 ^ 31)) end; lia.

Lemma have_rngE : forall b, 0 <= b <= 64 -> 5 <= (b + 42) / 8 <= 14.
Proof. intros b Hb. split; [apply Z.div_le_lower_bound | apply Z.div_le_upper_bound]; lia. Qed.



Lemma lh_blkE : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs -> 0 <= ds_bi_valid X <= 64 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate_stored + 0xa8)) : word) m s6u_rom) (mkst R (lh_pcE X) m s6u_rom)
    /\ HREGSE R /\ getr R 19 = zw 1 /\ getr R 10 = zw strm
    /\ getr R 11 = zw (szwrap 32 (cs_avail_out (ds_strm X))) /\ getr R 13 = zw (lh_haveE X)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 19]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hbv Hao. open_di HDI. open_hregs HRG.
  pose proof (ds6u_bi_validE _ _ _ _ Hsc) as C5940. pose proof (ds6u_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (zsl_avail_out s6u_segs _ _ _ _ _ Zs) as C32.
  unfold lh_pcE, lh_haveE. pose proof (have_rngE _ Hbv) as Hh8.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) ((ds_bi_valid X + 42) / 8)) as [Hlt|Hge].
  - run_open 12%nat [false; false; true] [RVal (EVar 40); RVal (EVar 39); RVal (EVar 41)] NoPins
      [(39%nat, 65); (40%nat, 2 ^ 63); (41%nat, 2 ^ 32)] [ds_bi_valid X; strm; cs_avail_out (ds_strm X)] X.
      5: (ob_sok_pre; ob_sok_one). 4: ob_fb_pre. 8: (ob_fb_one). 7: (ob_fb_one). 6: (ob_fb_one). 5: (ob_fb_one). 4: (ob_fb_one). 3: ob_vb. 2: ob_pins. 1: (ob_sc_pre; ob_sc_one). all: try u64_side.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  - run_open 12%nat [false; false; false] [RVal (EVar 40); RVal (EVar 39); RVal (EVar 41)] NoPins
      [(39%nat, 65); (40%nat, 2 ^ 63); (41%nat, 2 ^ 32)] [ds_bi_valid X; strm; cs_avail_out (ds_strm X)] X.
      5: (ob_sok_pre; ob_sok_one). 4: (ob_fb_pre; ob_fb_one). 3: ob_vb. 2: ob_pins. 1: (ob_sc_pre; ob_sc_one). all: try u64_side.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

 


 

Definition b2_lE (X : deflate_state) : Z := ds_strstart X - ds_block_start X.
Definition b2_hvE (X : deflate_state) : Z := cs_avail_out (ds_strm X) - lh_haveE X.
Definition b2_l0E (X : deflate_state) : Z :=
  if (b2_lE X <? 65535) && (cs_avail_in (ds_strm X) <? 65535 - b2_lE X) then b2_lE X + cs_avail_in (ds_strm X) else 65535.
Definition b2a_pcE (X : deflate_state) : word :=
  if b2_l0E X <? b2_hvE X then ((waddr! (AddrUS.f_deflate_stored + 0x10c)) : word)
  else ((waddr! (AddrUS.f_deflate_stored + 0x124)) : word).

 
Lemma sub_ovf_okE : forall a b, 0 <= b -> b <= a -> a < 2 ^ 31 ->
  (if 0 <? b then 1 else 0) = (if szwrap 64 (a - b) <? a then 1 else 0).
Proof.
  intros a b H0 H1 H2. rewrite (szwrap_small 64) by lia.
  destruct (Z.ltb_spec 0 b); destruct (Z.ltb_spec (a - b) a); lia.
Qed.

Lemma b2a_blkE : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs -> getr regs 10 = zw strm -> getr regs 11 = zw (szwrap 32 (cs_avail_out (ds_strm X))) ->
  getr regs 13 = zw (lh_haveE X) -> getr regs 19 = zw 1 ->
  0 <= ds_block_start X <= ds_strstart X -> ds_strstart X < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  lh_haveE X <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= lh_haveE X < 2 ^ 31 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate_stored + 0xd0)) : word) m s6u_rom) (mkst R (b2a_pcE X) m s6u_rom)
    /\ HREGSE R /\ getr R 19 = zw 1 /\ getr R 10 = zw strm
    /\ getr R 18 = zw (b2_l0E X) /\ getr R 11 = zw (szwrap 32 (b2_hvE X))
    /\ getr R 9 = zw (b2_lE X) /\ getr R 12 = zw (b2_lE X)
    /\ (forall r : reg, reg_in r [9; 11; 12; 14; 15; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 P11 P13 P19 Hbs Hss Hai Hao Hhv. open_di HDI. open_hregs HRG.
  pose proof (ds6u_block_start _ _ _ _ Hsc) as C152. pose proof (ds6u_strstart _ _ _ _ Hsc) as C172.
  pose proof (zsl_avail_in s6u_segs _ _ _ _ _ Zs) as C8.
  unfold b2a_pcE, b2_l0E, b2_hvE, b2_lE in *.
  Local Ltac b2a_run dirs X :=
    run 24%nat dirs [RVal (EVar 42); RVal (EVar 43); RVal (EVar 44)]
      [(10, EVar 39%nat); (11, EVar 40%nat); (13, EVar 41%nat); (19, ELit 1)]
      [(39%nat, 2 ^ 63); (41%nat, 2 ^ 31); (42%nat, 2 ^ 31); (43%nat, 2 ^ 31); (44%nat, 2 ^ 32)]
      [p_strm p; szwrap 32 (cs_avail_out (ds_strm X)); lh_haveE X; ds_block_start X; ds_strstart X; cs_avail_in (ds_strm X)] X;
    try (apply sub_ovf_okE; lia); try u64_side.
   
  Local Ltac b2a_T := try (apply sub_ovf_okE; lia); try u64_side.
  Local Ltac b2a_run_open dirs X :=
    run_open 24%nat dirs [RVal (EVar 42); RVal (EVar 43); RVal (EVar 44)]
      [(10, EVar 39%nat); (11, EVar 40%nat); (13, EVar 41%nat); (19, ELit 1)]
      [(39%nat, 2 ^ 63); (41%nat, 2 ^ 31); (42%nat, 2 ^ 31); (43%nat, 2 ^ 31); (44%nat, 2 ^ 32)]
      [p_strm p; szwrap 32 (cs_avail_out (ds_strm X)); lh_haveE X; ds_block_start X; ds_strstart X; cs_avail_in (ds_strm X)] X.
  rewrite <- (szw_subE (cs_avail_out (ds_strm X)) (lh_haveE X)).
  Local Ltac b2a_fin HRG Hms HR Hfr :=
    ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr.
  destruct (Z.ltb_spec (ds_strstart X - ds_block_start X) 65535) as [T1|T1]; cbn [andb].
  - destruct (Z.ltb_spec (cs_avail_in (ds_strm X)) (65535 - (ds_strstart X - ds_block_start X))) as [T2|T2]; cbv beta iota.
    + destruct (Z.ltb_spec (ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X)) (cs_avail_out (ds_strm X) - lh_haveE X)) as [T3|T3].
      * b2a_run_open [false; false; true; true] X. 5: (ob_sok_pre; ob_sok_one; b2a_T). 4: (ob_fb_pre; ob_fb_one; b2a_T). 3: (ob_vb; b2a_T). 2: (ob_pins; b2a_T). 1: ob_sc_pre. 7: (ob_sc_one; b2a_T). 6: (ob_sc_one; b2a_T). 5: (ob_sc_one; b2a_T). 4: (ob_sc_one; b2a_T). 3: (ob_sc_one; b2a_T). 2: (ob_sc_one; b2a_T). 1: (ob_sc_one; b2a_T). b2a_T. b2a_fin HRG Hms HR Hfr.
      * b2a_run_open [false; false; true; false] X. 5: (ob_sok_pre; ob_sok_one; b2a_T). 4: (ob_fb_pre; ob_fb_one; b2a_T). 3: (ob_vb; b2a_T). 2: (ob_pins; b2a_T). 1: ob_sc_pre. 7: (ob_sc_one; b2a_T). 6: (ob_sc_one; b2a_T). 5: (ob_sc_one; b2a_T). 4: (ob_sc_one; b2a_T). 3: (ob_sc_one; b2a_T). 2: (ob_sc_one; b2a_T). 1: (ob_sc_one; b2a_T). b2a_T. b2a_fin HRG Hms HR Hfr.
    + destruct (Z.ltb_spec 65535 (cs_avail_out (ds_strm X) - lh_haveE X)) as [T3|T3].
      * b2a_run_open [false; false; false; false] X. 5: (ob_sok_pre; ob_sok_one; b2a_T). 4: (ob_fb_pre; ob_fb_one; b2a_T). 3: (ob_vb; b2a_T). 2: (ob_pins; b2a_T). 1: ob_sc_pre. 7: (ob_sc_one; b2a_T). 6: (ob_sc_one; b2a_T). 5: (ob_sc_one; b2a_T). 4: (ob_sc_one; b2a_T). 3: (ob_sc_one; b2a_T). 2: (ob_sc_one; b2a_T). 1: (ob_sc_one; b2a_T). b2a_T. b2a_fin HRG Hms HR Hfr.
      * b2a_run_open [false; false; false; true] X. 5: (ob_sok_pre; ob_sok_one; b2a_T). 4: (ob_fb_pre; ob_fb_one; b2a_T). 3: (ob_vb; b2a_T). 2: (ob_pins; b2a_T). 1: ob_sc_pre. 7: (ob_sc_one; b2a_T). 6: (ob_sc_one; b2a_T). 5: (ob_sc_one; b2a_T). 4: (ob_sc_one; b2a_T). 3: (ob_sc_one; b2a_T). 2: (ob_sc_one; b2a_T). 1: (ob_sc_one; b2a_T). b2a_T. b2a_fin HRG Hms HR Hfr.
  - cbv beta iota.
    destruct (Z.ltb_spec 65535 (cs_avail_out (ds_strm X) - lh_haveE X)) as [T3|T3].
    + b2a_run_open [false; true; true] X. 5: (ob_sok_pre; ob_sok_one; b2a_T). 4: (ob_fb_pre; ob_fb_one; b2a_T). 3: (ob_vb; b2a_T). 2: (ob_pins; b2a_T). 1: (ob_sc_pre; ob_sc_one; b2a_T). b2a_T. b2a_fin HRG Hms HR Hfr.
    + b2a_run_open [false; true; false] X. 5: (ob_sok_pre; ob_sok_one; b2a_T). 4: (ob_fb_pre; ob_fb_one; b2a_T). 3: (ob_vb; b2a_T). 2: (ob_pins; b2a_T). 1: (ob_sc_pre; ob_sc_one; b2a_T). b2a_T. b2a_fin HRG Hms HR Hfr.
Qed.

 


 

Definition b2_allE (len left ain : Z) : bool := (left <=? len) && (len - left =? ain).

 
Lemma sx_mod_neE : forall len sx, 0 <= len < 2 ^ 31 -> - 2 ^ 31 <= sx < 2 ^ 31 -> len <> sx -> len <> sx mod 2 ^ 64.
Proof.
  intros len sx Hl Hs E. destruct (Z.leb_spec 0 sx) as [P|P].
  - rewrite Z.mod_small by lia. exact E.
  - rewrite <- (Z.mod_unique sx (2 ^ 64) (-1) (sx + 2 ^ 64)) by lia. lia.
Qed.

 
Lemma all_bitE : forall d a, 0 <= d < 2 ^ 31 -> 0 <= a < 2 ^ 32 ->
  (if Z.lxor (szwrap 32 d) (szwrap 32 a) mod 2 ^ 64 <? 1 then 1 else 0) = (if d =? a then 1 else 0).
Proof.
  intros d a Hd Ha. rewrite (szwrap_small 32 d) by lia.
  assert (Hsx : - 2 ^ 31 <= szwrap 32 a < 2 ^ 31).
  { unfold szwrap. change (2 ^ (32 - 1)) with (2 ^ 31). pose proof (Z.mod_pos_bound (a + 2 ^ 31) (2 ^ 32) ltac:(lia)). lia. }
  assert (Eda : (d =? a) = (d =? szwrap 32 a)).
  { destruct (Z.ltb_spec a (2 ^ 31)) as [L|L].
    - rewrite (szwrap_small 32 a) by lia. reflexivity.
    - assert (Neg : szwrap 32 a < 0).
      { unfold szwrap. change (2 ^ (32 - 1)) with (2 ^ 31).
        rewrite <- (Z.mod_add (a + 2 ^ 31) (-1) (2 ^ 32)) by lia. rewrite Z.mod_small by lia. lia. }
      destruct (Z.eqb_spec d a); destruct (Z.eqb_spec d (szwrap 32 a)); lia. }
  rewrite Eda. set (sx := szwrap 32 a) in *.
  rewrite (lxor_mod_pow2 d sx) by lia. rewrite (Z.mod_small d (2 ^ 64)) by lia.
  pose proof (Z.mod_pos_bound sx (2 ^ 64) ltac:(lia)) as Hsm.
  assert (Hnn : 0 <= Z.lxor d (sx mod 2 ^ 64)) by (apply Z.lxor_nonneg; split; intros; lia).
  destruct (Z.ltb_spec (Z.lxor d (sx mod 2 ^ 64)) 1) as [T|T].
  - assert (E0 : Z.lxor d (sx mod 2 ^ 64) = 0) by lia. apply (proj1 (Z.lxor_eq_0_iff _ _)) in E0.
    destruct (Z.eqb_spec d sx) as [E|E]; [reflexivity | exfalso; exact (sx_mod_neE d sx Hd Hsx E E0)].
  - destruct (Z.eqb_spec d sx) as [E|E]; [| reflexivity].
    exfalso. rewrite <- E in T. rewrite (Z.mod_small d (2 ^ 64)) in T by lia. rewrite Z.lxor_nilpotent in T. lia.
Qed.

Local Ltac all_reg HR :=
  lazymatch goal with |- getr _ 11 = _ =>
    let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A; nf; f_equal; apply all_bitE; lia end.
Definition b2c_pcE (len : Z) : word :=
  if len <? MINB then ((waddr! (AddrUS.f_deflate_stored + 0x140)) : word) else ((waddr! (AddrUS.f_deflate_stored + 0x154)) : word).

Lemma b2c_10cE : forall regs m1 m X len,
  DIE m1 m X -> HREGSE regs -> getr regs 18 = zw len -> getr regs 9 = zw (b2_lE X) -> getr regs 12 = zw (b2_lE X) ->
  getr regs 10 = zw strm -> 0 <= len <= 65535 -> 0 <= b2_lE X < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate_stored + 0x10c)) : word) m s6u_rom) (mkst R (b2c_pcE len) m s6u_rom)
    /\ HREGSE R /\ getr R 18 = zw len /\ getr R 11 = zw (if b2_allE len (b2_lE X) (cs_avail_in (ds_strm X)) then 1 else 0)
    /\ (forall r : reg, reg_in r [11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X len HDI HRG P18 P9 P12 P10 Hl Hlf Hai. open_di HDI. open_hregs HRG.
  pose proof (zsl_avail_in s6u_segs _ _ _ _ _ Zs) as C8.
  unfold b2c_pcE, b2_allE.
  Local Ltac b2c_run dirs len X :=
    run 12%nat dirs [RVal (EVar 42)] [(18, EVar 39%nat); (9, EVar 40%nat); (12, EVar 40%nat); (10, EVar 41%nat)]
      [(39%nat, 65536); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63); (42%nat, 2 ^ 32)]
      [len; b2_lE X; p_strm p; cs_avail_in (ds_strm X)] X;
    try u64_side. Local Ltac b2c_T := try u64_side. Local Ltac b2c_run_open dirs len X := run_open 12%nat dirs [RVal (EVar 42)] [(18, EVar 39%nat); (9, EVar 40%nat); (12, EVar 40%nat); (10, EVar 41%nat)] [(39%nat, 65536); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63); (42%nat, 2 ^ 32)] [len; b2_lE X; p_strm p; cs_avail_in (ds_strm X)] X.
  Local Ltac b2c_fin HRG Hms HR Hfr :=
    ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [first [reg1 HR Hfr | all_reg HR]|]); fr_weak Hfr.
  destruct (Z.leb_spec (b2_lE X) len) as [T1|T1]; cbn [andb].
  - destruct (Z.ltb_spec len MINB) as [T2|T2].
    + b2c_run_open [true; false] len X. 5: ob_sok. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one. 3: ob_vb. 2: ob_pins. 1: ob_sc. all: b2c_T. b2c_fin HRG Hms HR Hfr.
    + b2c_run_open [true; true] len X. 5: ob_sok. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one. 3: ob_vb. 2: ob_pins. 1: ob_sc. all: b2c_T. b2c_fin HRG Hms HR Hfr.
  - destruct (Z.ltb_spec len MINB) as [T2|T2].
    + b2c_run_open [false; true] len X. 5: ob_sok. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one. 3: ob_vb. 2: ob_pins. 1: ob_sc. all: b2c_T. b2c_fin HRG Hms HR Hfr.
    + b2c_run_open [false; false] len X. 5: ob_sok. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one. 3: ob_vb. 2: ob_pins. 1: ob_sc. all: b2c_T. b2c_fin HRG Hms HR Hfr.
Qed.

Lemma b2c_124E : forall regs m1 m X len,
  DIE m1 m X -> HREGSE regs -> getr regs 11 = zw len -> getr regs 9 = zw (b2_lE X) -> getr regs 12 = zw (b2_lE X) ->
  getr regs 10 = zw strm -> 0 <= len <= 65535 -> 0 <= b2_lE X < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate_stored + 0x124)) : word) m s6u_rom) (mkst R (b2c_pcE len) m s6u_rom)
    /\ HREGSE R /\ getr R 18 = zw len /\ getr R 11 = zw (if b2_allE len (b2_lE X) (cs_avail_in (ds_strm X)) then 1 else 0)
    /\ (forall r : reg, reg_in r [11; 12; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X len HDI HRG P11 P9 P12 P10 Hl Hlf Hai. open_di HDI. open_hregs HRG.
  pose proof (zsl_avail_in s6u_segs _ _ _ _ _ Zs) as C8.
  unfold b2c_pcE, b2_allE.
  Local Ltac b2c4_run dirs len X :=
    run 12%nat dirs [RVal (EVar 42)] [(11, EVar 39%nat); (9, EVar 40%nat); (12, EVar 40%nat); (10, EVar 41%nat)]
      [(39%nat, 65536); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63); (42%nat, 2 ^ 32)]
      [len; b2_lE X; p_strm p; cs_avail_in (ds_strm X)] X;
    try u64_side. Local Ltac b2c4_T := try u64_side. Local Ltac b2c4_run_open dirs len X := run_open 12%nat dirs [RVal (EVar 42)] [(11, EVar 39%nat); (9, EVar 40%nat); (12, EVar 40%nat); (10, EVar 41%nat)] [(39%nat, 65536); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63); (42%nat, 2 ^ 32)] [len; b2_lE X; p_strm p; cs_avail_in (ds_strm X)] X.
  Local Ltac b2c4_fin HRG Hms HR Hfr :=
    ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [first [reg1 HR Hfr | all_reg HR]|]); fr_weak Hfr.
  destruct (Z.leb_spec (b2_lE X) len) as [T1|T1]; cbn [andb].
  - destruct (Z.ltb_spec len MINB) as [T2|T2].
    + b2c4_run_open [false; false] len X. 5: ob_sok. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one. 3: ob_vb. 2: ob_pins. 1: ob_sc. all: b2c4_T. b2c4_fin HRG Hms HR Hfr.
    + b2c4_run_open [false; true] len X. 5: ob_sok. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one. 3: ob_vb. 2: ob_pins. 1: ob_sc. all: b2c4_T. b2c4_fin HRG Hms HR Hfr.
  - destruct (Z.ltb_spec len MINB) as [T2|T2].
    + b2c4_run_open [true; true] len X. 5: ob_sok. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one. 3: ob_vb. 2: ob_pins. 1: ob_sc. all: b2c4_T. b2c4_fin HRG Hms HR Hfr.
    + b2c4_run_open [true; false] len X. 5: ob_sok. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one. 3: ob_vb. 2: ob_pins. 1: ob_sc. all: b2c4_T. b2c4_fin HRG Hms HR Hfr.
Qed.

 


 

Definition b2d_brkE (len : Z) (all : bool) : bool := (flush =? 0) || ((len =? 0) && negb (flush =? 4)) || negb all.
Definition b2d_pcE (len : Z) (all : bool) : word :=
  if b2d_brkE len all then ((waddr! (AddrUS.f_deflate_stored + 0x370)) : word) else ((waddr! (AddrUS.f_deflate_stored + 0x154)) : word).

Lemma b2d_140E : forall regs m1 m X len (all : bool),
  DIE m1 m X -> HREGSE regs -> getr regs 18 = zw len -> getr regs 11 = zw (if all then 1 else 0) -> 0 <= len <= 65535 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate_stored + 0x140)) : word) m s6u_rom) (mkst R (b2d_pcE len all) m s6u_rom)
    /\ HREGSE R /\ getr R 18 = zw len /\ getr R 11 = zw (if all then 1 else 0)
    /\ (forall r : reg, reg_in r [12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X len all HDI HRG P18 P11 Hl. open_di HDI. open_hregs HRG.
  unfold b2d_pcE, b2d_brkE.
  

  Local Ltac fl_norm len :=
    repeat match goal with
           | H : flush = _ |- context [flush] => rewrite H
           | H : flush <> 0 |- context [flush =? 0] => rewrite (proj2 (Z.eqb_neq flush 0) H)
           | H : flush <> 4 |- context [flush =? 4] => rewrite (proj2 (Z.eqb_neq flush 4) H)
           | H : len = 0 |- context [len] => rewrite H
           | H : len <> 0 |- context [0 <? len] => rewrite (proj2 (Z.ltb_lt 0 len) ltac:(lia))
           end.
  Local Ltac b2d_run dirs len av X :=
    run 6%nat dirs NoReads [(18, EVar 39%nat); (11, EVar 40%nat)] [(39%nat, 65536); (40%nat, 2)] [len; av] X;
    try (fl_norm len; cbn; first [reflexivity | lia | rewrite ?Z.land_0_r, ?Z.land_0_l; first [reflexivity | lia]]). Local Ltac b2d_T len := try (fl_norm len; cbn; first [reflexivity | lia | rewrite ?Z.land_0_r, ?Z.land_0_l; first [reflexivity | lia]]). Local Ltac b2d_run_open dirs len av X := run_open 6%nat dirs NoReads [(18, EVar 39%nat); (11, EVar 40%nat)] [(39%nat, 65536); (40%nat, 2)] [len; av] X.
  Local Ltac b2d_fin HRG Hms HR Hfr :=
    ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr.
  destruct all; cbv beta iota in P11 |- *.
  - cbn [negb]. rewrite Bool.orb_false_r.
    destruct (Z.eq_dec flush 0) as [F0|F0].
    + rewrite (proj2 (Z.eqb_eq flush 0) F0). cbn [orb].
      b2d_run_open [true] len 1 X. 5: ob_sok. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one. 3: ob_vb. 2: ob_pins. 1: ob_sc. all: b2d_T len. b2d_fin HRG Hms HR Hfr.
    + rewrite (proj2 (Z.eqb_neq flush 0) F0). cbn [orb].
      destruct (Z.eq_dec len 0) as [L0|L0].
      * rewrite (proj2 (Z.eqb_eq len 0) L0). cbn [andb].
        destruct (Z.eq_dec flush 4) as [F4e|F4e].
        -- rewrite (proj2 (Z.eqb_eq flush 4) F4e). cbn [negb].
           b2d_run_open [false] len 1 X. 5: ob_sok. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one. 3: ob_vb. 2: ob_pins. 1: ob_sc. all: b2d_T len. b2d_fin HRG Hms HR Hfr.
        -- rewrite (proj2 (Z.eqb_neq flush 4) F4e). cbn [negb].
           b2d_run_open [true] len 1 X. 5: ob_sok. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one. 3: ob_vb. 2: ob_pins. 1: ob_sc. all: b2d_T len. b2d_fin HRG Hms HR Hfr.
      * rewrite (proj2 (Z.eqb_neq len 0) L0). cbn [andb].
         
        destruct (Z.eq_dec flush 4) as [F4e|F4e].
        -- b2d_run_open [false] len 1 X. 5: ob_sok. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one. 3: ob_vb. 2: ob_pins. 1: ob_sc. all: b2d_T len. b2d_fin HRG Hms HR Hfr.
        -- b2d_run_open [false] len 1 X. 5: ob_sok. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one. 3: ob_vb. 2: ob_pins. 1: ob_sc. all: b2d_T len. b2d_fin HRG Hms HR Hfr.
  - cbn [negb]. rewrite Bool.orb_true_r.
    b2d_run_open [true] len 0 X. 5: ob_sok. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one. 3: ob_vb. 2: ob_pins. 1: ob_sc. all: b2d_T len. b2d_fin HRG Hms HR Hfr.
Qed.

 
 
 

Definition b2_lastE (all : bool) : Z := if (flush =? 4) && all then 1 else 0.

Lemma land_f4_allE : forall all : bool, Z.land F4 (if all then 1 else 0) = b2_lastE all.
Proof. intros all. unfold b2_lastE. destruct (flush =? 4), all; reflexivity. Qed.

Lemma b2e_154E : forall regs m1 m X len (all : bool),
  DIE m1 m X -> HREGSE regs -> getr regs 18 = zw len -> getr regs 11 = zw (if all then 1 else 0) -> 0 <= len <= 65535 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate_stored + 0x154)) : word) m s6u_rom) (mkst R ((waddr! AddrUS.f__tr_stored_block) : word) m s6u_rom)
    /\ HREGSE R /\ getr R 18 = zw len /\ getr R 19 = zw (b2_lastE all)
    /\ getr R 10 = zw S /\ getr R 11 = zw 0 /\ getr R 12 = zw 0 /\ getr R 13 = zw (b2_lastE all)
    /\ getr R 1 = ((waddr! (AddrUS.f_deflate_stored + 0x16c)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 19]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X len all HDI HRG P18 P11 Hl. open_di HDI. open_hregs HRG.
   
  rewrite <- (land_f4_allE all).
   
  Local Ltac land_reg HR :=
    lazymatch goal with |- getr _ ?r = _ =>
      let A := fresh "A" in symex_reg HR r as A; rewrite A; nf; destruct (flush =? 4); cbn; reflexivity end.
  destruct all; cbv beta iota in P11 |- *.
  - run_open 10%nat (@nil bool) NoReads [(18, EVar 39%nat); (11, ELit 1)] [(39%nat, 65536)] [len] X. 5: ob_sok. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [first [reg1 HR Hfr | land_reg HR]|]). fr_weak Hfr.
  - run 10%nat (@nil bool) NoReads [(18, EVar 39%nat); (11, ELit 0)] [(39%nat, 65536)] [len] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [first [reg1 HR Hfr | land_reg HR]|]). fr_weak Hfr.
Qed.

End Walk.
End FXG.
