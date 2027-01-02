(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Defl6w_4 Defl6w_4E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import RefDeflateTrl1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateSetters.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_6_free Defl6_M_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u DS6u Callee6u CalleeKits6u TreesRod6u TreesApi6u TrApi6u FillWin6uA DeflBlkApi6u DeflBlkApi6uE DeflKit6u DeflKit6uE FlushPend6u DeflSlow6u_8 DeflSlow6u_9 Defl6uApi Defl6u_1 Defl6u_1E Defl6u_2 Defl6u_3 Defl6u_4 Defl6u_4E.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6w_5.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
Local Abbreviation strm := (p_strm p).
Local Abbreviation SP := (sp - 64).
Hypothesis HF : DFHE ROM mem S p zp ds flush ra sp.
Let HH : DKHE ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u := dfh_KE _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS6u S p zp := dfh_PE _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DIE := (DeflKit6uE.DIE ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).
Let HL : ZRH6uE DEFL_K6u mem S sp p zp ds := dsh_LE _ _ _ _ _ _ _ _ _ _ _ HH.

Local Abbreviation HREGSE := (Defl6u_1E.HREGSE S p flush sp).
Local Abbreviation HREGS_viaE := (Defl6u_1E.HREGS_viaE S p flush sp).
Local Abbreviation HPINSE := Defl6u_1E.HPINSE.
Local Abbreviation dVBE := Defl6u_1E.dVBE.
Local Abbreviation frame_imgE := (Defl6u_1E.frame_imgE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_statusE := (Defl6u_1E.DI_st_statusE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation t30_pcE := (Defl6u_4E.t30_pcE flush).
Local Abbreviation t30_blkE := (Defl6u_4E.t30_blkE ROM mem S p zp ds flush ra sp HF).

 
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_viaE _ _ _ HRG Hfr); reflexivity.

Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | apply even_plus_shl1; [assumption | lia | lia]
            | change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | symex_read_auto
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia] ].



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
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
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
Local Ltac ob_tail := match goal with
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


Local Ltac ob_fbq := intros; first [apply Z.mod_pos_bound; lia | lia].
Local Ltac ob_fb :=
  (cbn [fb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I;
   try solve [ob_fbq];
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
 
Local Ltac ob_sc_a := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac ob_sc_b := (symex_cbn; symex_auto); ob_tail.
Local Ltac ob_sok_a := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end.
Local Ltac ob_sok_b :=
  (try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
Local Ltac run_genE pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVBE ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfCu fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run_gen_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVBE ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs dfCu fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac open_diE HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped, DEFL_K6u in MF;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (region_factsE _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flushE _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (mapped_iE _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (mapped_iE _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let PS := fresh "PS" in let Pstrm := fresh "Pstrm" in let Pin := fresh "Pin" in let Pza := fresh "Pza" in let Pzf := fresh "Pzf" in
  pose proof (dpu_S _ _ _ HP) as PS; pose proof (dpu_strm _ _ _ HP) as Pstrm; pose proof (dpu_in _ _ _ HP) as Pin;
  pose proof (dpu_za _ _ _ HP) as Pza; pose proof (dpu_zf _ _ _ HP) as Pzf;
  let FRI := fresh "FRI" in pose proof frame_imgE as FRI;
  let US8 := fresh "US8" in let UST8 := fresh "UST8" in let UPB1 := fresh "UPB1" in let UO := fresh "UO" in
  pose proof (zrh_S8E _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_strm8E _ _ _ _ _ _ _ HL) as UST8;
  pose proof (zrh_PB1E _ _ _ _ _ _ _ HL) as UPB1; pose proof (zrh_OE _ _ _ _ _ _ _ HL) as UO;
  unfold DEFL_FR6u in MF, Hsp.

Local Ltac open_hregsE HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in
  pose proof HRG as (P8 & P2 & P9 & P18).

Local Ltac reg1E HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); first [reflexivity | assumption | symmetry; assumption] end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | symmetry; assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Local Ltac ex1E := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2E := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.
Local Ltac sc_cellE Hsc lem C := pose proof (lem _ _ _ _ Hsc) as C.

Local Abbreviation DI_put_byteE := (Defl6w_4E.DI_put_byteE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_wrap'E := (Defl6u_4E.DI_st_wrap'E ROM mem S p zp ds flush ra sp HF).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Let HWF : DWF ds := dsh_wfE _ _ _ _ _ _ _ _ _ _ _ HH.
Local Ltac clear_apartsE := repeat match goal with H : _ \/ _ |- _ => clear H end.
Local Ltac apartFE i j H :=
  pose proof (apart_ijE _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, ZRF in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE, DEFL_K6u in H.
Local Ltac zs_cellE Zs lem C := pose proof (lem s6u_segs _ _ _ _ _ Zs) as C.

 

Local Ltac tbsc :=
  first [ reflexivity | lia
        | rewrite ?DeflateSetters.pending_put_byte; lia
        | vm_compute; reflexivity ].

Lemma t30_blk2E : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs -> getr regs 10 = zw strm -> getr regs 11 = zw flush -> flush = 4 -> ds_wrap X = 2 ->
  0 <= cs_adler (ds_strm X) < 2 ^ 32 -> 0 <= cs_total_in (ds_strm X) < 2 ^ 64 ->
  0 <= ds_pending X -> ds_pending X + 8 <= PBL ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xfec)) : word) m s6u_rom) (mkst R ((waddr! (AddrUS.f_deflate + 0x11ec)) : word) M s6u_rom)
    /\ DIE m1 M (tb_post X)
    /\ HREGSE R
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 P11 Hf4 Hw Had Hti Hp0 Hp8. open_diE HDI. open_hregsE HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cellE Hsc ds6u_wrap C48. rewrite Hw in C48. sc_cellE Hsc ds6u_pending C40. sc_cellE Hsc ds6u_pending_buf C16.
  zs_cellE Zs (@zsl_adler) Z96. zs_cellE Zs (@zsl_total_in) Z16.
  apartFE 1%nat 5%nat A15. apartFE 1%nat 6%nat A16. apartFE 5%nat 6%nat A56.
  run_gen_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 35%nat); (11, EVar 34%nat)] 300%nat
    [true; false; false;
     false; false; false; false; false; false; false; false; false; false; false; false;
     false; false; false; false; false; false; false; false; false; false; false; false]
    [RVal (ELit 2); RVal (EVar 36); RVal (EVar 38); RVal (EVar 37); RVal (EVar 39)]
    [(36%nat, 2 ^ 32); (37%nat, 2 ^ 63); (38%nat, 2 ^ 62); (39%nat, 2 ^ 64)]
    [cs_adler (ds_strm X); PB; ds_pending X; cs_total_in (ds_strm X)]. 5: ob_sok_a. 17: ob_sok_b. 16: ob_sok_b. 15: ob_sok_b. 14: ob_sok_b. 13: ob_sok_b. 12: ob_sok_b. 11: ob_sok_b. 10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 35: ob_sc_b. 34: ob_sc_b. 33: ob_sc_b. 32: ob_sc_b. 31: ob_sc_b. 30: ob_sc_b. 29: ob_sc_b. 28: ob_sc_b. 27: ob_sc_b. 26: ob_sc_b. 25: ob_sc_b. 24: ob_sc_b. 23: ob_sc_b. 22: ob_sc_b. 21: ob_sc_b. 20: ob_sc_b. 19: ob_sc_b. 18: ob_sc_b. 17: ob_sc_b. 16: ob_sc_b. 15: ob_sc_b. 14: ob_sc_b. 13: ob_sc_b. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
  clear_apartsE.
  ex2E. split; [exact Hms|]. split.
  { unfold tb_post. cbv zeta.
    do 8 (eapply DI_put_byteE; [| tbsc | tbsc | tbsc | tbsc | tbsc]).
    exact HDI. }
  split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

 

Lemma t38_blk2E : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs -> ds_wrap X = 2 -> 0 <= ds_pending X < 2 ^ 63 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x11f4)) : word) m s6u_rom) (mkst R ((waddr! (AddrUS.f_deflate + 0xf28)) : word) M s6u_rom)
    /\ DIE m1 M (Defl6_6_free.t2_st X)
    /\ getr R 2 = zw SP /\ getr R 12 = zw (if ds_pending X =? 0 then 1 else 0)
    /\ (forall r : reg, reg_in r [10; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hw Hpd. open_diE HDI. open_hregsE HRG.
  sc_cellE Hsc ds6u_wrap C48. sc_cellE Hsc ds6u_pending C40.
  unfold Defl6_6_free.t2_st. rewrite Hw in C48 |- *. cbn [Z.ltb Z.compare Z.opp].
  apartFE 1%nat 6%nat A16.
  destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
  - rewrite Hz in C40.
    run_gen_open HPINSE 16%nat [false] [RVal (ELit 2); RVal (ELit 0)] NoBounds (@nil Z). 5: ob_sok_a. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    clear_apartsE.
    lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes ?M1 (zw ?a) (Z_to_le_bytes 4 ?v)) _) =>
      pose proof (DI_st_wrap'E m1 M1 X v (-2) a HDI ltac:(lia) ltac:(reflexivity)) as HDI2 end.
    ex2E. split; [exact Hms|]. split; [exact HDI2|]. split; [reg1E HR Hfr|]. split; [reg1E HR Hfr | fr_weak Hfr].
  - run_gen_open HPINSE 16%nat [false] [RVal (ELit 2); RVal (EVar 36)] [(36%nat, 2 ^ 63)] [ds_pending X]. 5: ob_sok_a. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    clear_apartsE.
    lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes ?M1 (zw ?a) (Z_to_le_bytes 4 ?v)) _) =>
      pose proof (DI_st_wrap'E m1 M1 X v (-2) a HDI ltac:(lia) ltac:(reflexivity)) as HDI2 end.
    ex2E. split; [exact Hms|]. split; [exact HDI2|]. split; [reg1E HR Hfr|].
    split; [symex_reg HR (12%bv : reg) as A12; rewrite A12; f_equal; destruct (Z.ltb_spec (ds_pending X) 1); lia | fr_weak Hfr].
Qed.




Lemma t30_blknE : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs -> getr regs 10 = zw strm -> getr regs 11 = zw flush ->
  (ds_wrap X = 2 \/ ds_wrap X = -2) -> (flush = 4 -> ds_wrap X = -2) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xfec)) : word) m s6u_rom) (mkst R (Defl6u_4E.t30_pcE flush X) m s6u_rom)
    /\ HREGSE R
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 P11 Hw Hf4. open_diE HDI. open_hregsE HRG.
  sc_cellE Hsc ds6u_wrap C48.
  unfold Defl6u_4E.t30_pcE.
  destruct (Z.eqb_spec flush 4) as [Ef|Ef]; cbn [negb].
  - rewrite (Hf4 Ef) in C48 |- *. cbn [Z.leb Z.compare].
    assert (RD48 : exists bs, rdn s6u_segs m (zw (S + 48)) 4 = Some bs /\ bytes_le_to_Z bs = 4294967294)
      by exact (cell_read_at s6u_segs m (S + 48) 4 _ _ C48 eq_refl).
    run_gen_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 35%nat); (11, EVar 34%nat)] 8%nat
      [true; true] [RVal (ELit 4294967294)] NoBounds (@nil Z). 5: ob_sok_a. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    ex1E. split; [exact Hms|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
  - run_gen_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 35%nat); (11, EVar 34%nat)] 4%nat
      [false] NoReads NoBounds (@nil Z). 5: ob_sok_a. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 1: ob_sc_b.
    ex1E. split; [exact Hms|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

End Walk.
End FXG.
