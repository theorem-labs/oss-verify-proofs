(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateBlock Require Spec Strategy.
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
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel RefDeflateHdr3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DS6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Callee6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import CalleeKits6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import TreesRod6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import TreesApi6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import TrApi6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import FillWin6uA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflBlkApi6u DeflBlkApi6uE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflKit6u DeflKit6uE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import FlushPend6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflSlow6u_8. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflSlow6u_9. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6uApi. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6u_1 Defl6u_1E. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6u_3 Defl6u_3E. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflHuff6u_M DeflHuff6u_ME. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflRle6u_M DeflRle6u_ME. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import Defl6g_M.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6u_calls.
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
Local Abbreviation SP := (sp - 64).
Hypothesis HF : DFHE ROM mem S p zp ds flush ra sp.
Let HH : DKHE ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u := dfh_KE _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS6u S p zp := dfh_PE _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DIE := (DeflKit6uE.DIE ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation GDE := (DeflKit6uE.GDE S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation GDoE := (DeflKit6uE.GDoE S p zp ds sp DEFL_K6u DEFL_FR6u).

Let HL : ZRH6uE DEFL_K6u mem S sp p zp ds := dsh_LE _ _ _ _ _ _ _ _ _ _ _ HH.

Local Abbreviation HREGSE := (Defl6u_1E.HREGSE S p flush sp).
Local Abbreviation HREGS_viaE := (Defl6u_1E.HREGS_viaE S p flush sp).
Local Abbreviation HPINSE := Defl6u_1E.HPINSE.
Local Abbreviation dVBE := Defl6u_1E.dVBE.
Local Abbreviation img_DIE := (Defl6u_1E.img_DIE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation frame_imgE := (Defl6u_1E.frame_imgE ROM mem S p zp ds flush ra sp HF).

 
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

Local Ltac run_genE pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVBE ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfCs fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac runE fuel dirs rds vbx pvx := run_genE HPINSE fuel dirs rds vbx pvx.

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
Local Ltac sc_cellE Hsc lem C := pose proof (lem _ _ _ _ Hsc) as C.

 

Lemma call_blk_storedE : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs -> getr regs 11 = zw flush -> ds_level X = 0 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xe44)) : word) m s6u_rom) (mkst R ((waddr! AddrUS.f_deflate_stored) : word) m s6u_rom)
    /\ HREGSE R /\ getr R 10 = zw S /\ getr R 11 = zw flush /\ getr R 2 = zw SP /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0xe74)) : word)
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P11 Hlv. open_diE HDI. open_hregsE HRG.
  sc_cellE Hsc ds6u_level C196. rewrite Hlv in C196.
  run_genE (HPINSE ++ [(11, EVar 34%nat)]) 8%nat [true] [RVal (ELit 0)] NoBounds (@nil Z).
  ex1E. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1E HR Hfr|]). fr_weak Hfr.
Qed.

Lemma call_blk_huffE : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs -> getr regs 11 = zw flush -> 0 < ds_level X < 2 ^ 31 -> ds_strategy X = 2 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xe44)) : word) m s6u_rom) (mkst R ((waddr! AddrUS.f_deflate_huff) : word) m s6u_rom)
    /\ HREGSE R /\ getr R 10 = zw S /\ getr R 11 = zw flush /\ getr R 2 = zw SP /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0xe68)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P11 Hlv Hstr. open_diE HDI. open_hregsE HRG.
  sc_cellE Hsc ds6u_level C196. sc_cellE Hsc ds6u_strategy C200. rewrite Hstr in C200.
  pose proof (sx32_u64_nz (ds_level X) ltac:(lia)) as Hsx.
  run_genE (HPINSE ++ [(11, EVar 34%nat)]) 12%nat [false; false; false] [RVal (EVar 36); RVal (ELit 2)] [(36%nat, 2 ^ 31)] [ds_level X].
  ex1E. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1E HR Hfr|]). fr_weak Hfr.
Qed.

Lemma call_blk_rleE : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs -> getr regs 11 = zw flush -> 0 < ds_level X < 2 ^ 31 -> ds_strategy X = 3 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xe44)) : word) m s6u_rom) (mkst R ((waddr! AddrUS.f_deflate_rle) : word) m s6u_rom)
    /\ HREGSE R /\ getr R 10 = zw S /\ getr R 11 = zw flush /\ getr R 2 = zw SP /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0xe94)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P11 Hlv Hstr. open_diE HDI. open_hregsE HRG.
  sc_cellE Hsc ds6u_level C196. sc_cellE Hsc ds6u_strategy C200. rewrite Hstr in C200.
  pose proof (sx32_u64_nz (ds_level X) ltac:(lia)) as Hsx.
  run_genE (HPINSE ++ [(11, EVar 34%nat)]) 12%nat [false; true] [RVal (EVar 36); RVal (ELit 3)] [(36%nat, 2 ^ 31)] [ds_level X].
  ex1E. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1E HR Hfr|]). fr_weak Hfr.
Qed.

 
Local Ltac cfg_case HRc X L :=
  let a := eval vm_compute in (AddrUS.d_configuration_table + 16 * L + 8) in
  let v := eval vm_compute in (cfg6u_fn L) in
  let CF := fresh "CF" in
  pose proof (cfg6u_fn_cell _ L a v ltac:(lia) ltac:(reflexivity) ltac:(reflexivity) HRc) as CF;
  runE 24%nat [false; false; true; false; false] [RVal (ELit L); RVal (EVar 36); RVal (ELit v)] [(36%nat, 2 ^ 31)] [ds_strategy X].

Lemma call_blk_cfgE : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs -> 1 <= ds_level X <= 9 ->
  0 <= ds_strategy X < 2 ^ 31 -> ds_strategy X <> 2 -> ds_strategy X <> 3 ->
  rom_clear m1 AddrUS.img_lo AddrUS.a___init_ssp_1 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xe44)) : word) m s6u_rom) (mkst R (zw (cfg6u_fn (ds_level X))) m s6u_rom)
    /\ HREGSE R /\ getr R 10 = zw S /\ getr R 11 = zw flush /\ getr R 2 = zw SP /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0xec8)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hlv Hsb Hn2 Hn3 HR1. open_diE HDI. open_hregsE HRG.
  sc_cellE Hsc ds6u_level C196. sc_cellE Hsc ds6u_strategy C200.
  pose proof (img_DIE m1 m X _ _ HDI HR1 ltac:(lia) ltac:(lia)) as HRc.
  assert (ds_level X = 1 \/ ds_level X = 2 \/ ds_level X = 3 \/ ds_level X = 4 \/ ds_level X = 5 \/ ds_level X = 6 \/
          ds_level X = 7 \/ ds_level X = 8 \/ ds_level X = 9) as HL' by lia.
  destruct HL' as [E | [E | [E | [E | [E | [E | [E | [E | E]]]]]]]]; rewrite E in C196 |- *; unfold cfg6u_fn; cbn [Z.eqb Z.leb Z.compare Pos.compare Pos.compare_cont];
    symex_pc_lit.
   
  - cfg_case HRc X 1. ex1E; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1E HR Hfr|]); fr_weak Hfr.
  - cfg_case HRc X 2. ex1E; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1E HR Hfr|]); fr_weak Hfr.
  - cfg_case HRc X 3. ex1E; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1E HR Hfr|]); fr_weak Hfr.
  - cfg_case HRc X 4. ex1E; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1E HR Hfr|]); fr_weak Hfr.
  - cfg_case HRc X 5. ex1E; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1E HR Hfr|]); fr_weak Hfr.
  - cfg_case HRc X 6. ex1E; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1E HR Hfr|]); fr_weak Hfr.
  - cfg_case HRc X 7. ex1E; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1E HR Hfr|]); fr_weak Hfr.
  - cfg_case HRc X 8. ex1E; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1E HR Hfr|]); fr_weak Hfr.
  - cfg_case HRc X 9. ex1E; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1E HR Hfr|]); fr_weak Hfr.
Qed.

 

Local Ltac hop_tac :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfCs 1%nat (@nil bool) (@nil (option expr)) (@nil (Z * expr)) NoBounds NoRegions (@nil Z) NoVals F0 F0'
          (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R; split; [exact H|] end;
  lazymatch goal with H : forall r : reg, reg_in r _ = false -> getr _ r = getr _ r |- _ => fr_weak H end.

Lemma hop_e98E : forall regs m,
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xe68)) : word) m s6u_rom) (mkst R ((waddr! (AddrUS.f_deflate + 0xec8)) : word) m s6u_rom)
    /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof. intros regs m. hop_tac. Qed.

Lemma hop_ea4E : forall regs m,
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xe74)) : word) m s6u_rom) (mkst R ((waddr! (AddrUS.f_deflate + 0xec8)) : word) m s6u_rom)
    /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof. intros regs m. hop_tac. Qed.

Lemma hop_ec4E : forall regs m,
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xe94)) : word) m s6u_rom) (mkst R ((waddr! (AddrUS.f_deflate + 0xec8)) : word) m s6u_rom)
    /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof. intros regs m. hop_tac. Qed.

 

Lemma call_lzuE : forall (entry K : Z) (f : deflate_state -> Z -> deflate_state * block_state) (SAFE : deflate_state -> Z -> Prop) (ra' : word),
  lz_contract6uE ROM entry K f SAFE -> 0 <= K <= DEFL_K6u - DEFL_FR6u -> ret_ok ra' ->
  forall regs m1 m X,
  DIE m1 m X -> SAFE X flush ->
  getr regs 10 = zw S -> getr regs 11 = zw flush -> getr regs 2 = zw SP -> getr regs 1 = ra' ->
  exists R m',
    msteps s6u_segs (mkst regs (zw entry) m s6u_rom) (mkst R ra' m' s6u_rom)
    /\ DIE m1 m' (fst (f X flush))
    /\ getr R 10 = zw (bs_code (snd (f X flush))) /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r).
Proof.
  intros entry K f SAFE ra' LZ HK Hra regs m1 m X HDI HSAFE P10 P11 P2 P1. unfold DEFL_K6u, DEFL_FR6u in HK.
  pose proof HDI as (HB & HR & HS3). pose proof HS3 as (Ews & Ehs & Elbs).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HB as (_ & _ & _ & Hpb & Epbl & _).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_factsE _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). unfold DEFL_K6u in Hsp.
  pose proof (dsh_flushE _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl. unfold DEFL_K6u, DEFL_FR6u in MF.
  assert (HL' : ZRH6uE K m S SP p zp X).
  { constructor.
    - lia.
    - unfold ZRF. rewrite Ews, Ehs, Elbs, Eout.
      pose proof (zrh_rngE _ _ _ _ _ _ _ HL) as HRG0. unfold ZRF, DEFL_K6u in HRG0.
      apply Forall_cons_iff in HRG0 as [_ HRG0]. constructor; [cbn [fst snd]; lia | exact HRG0].
    - exact (zrh_in64E _ _ _ _ _ _ _ HL).
    - rewrite Ein. exact (zrh_ilenE _ _ _ _ _ _ _ HL).
    - exact (zrh_WE _ _ _ _ _ _ _ HL).
    - exact (zrh_HDE _ _ _ _ _ _ _ HL).
    - exact (zrh_PVE _ _ _ _ _ _ _ HL).
    - unfold ZRF. rewrite Ews, Ehs, Elbs, Eout.
      pose proof (zrh_mapE _ _ _ _ _ _ _ HL) as HM0. unfold ZRF, DEFL_K6u in HM0. apply Forall_cons_iff in HM0 as [_ HM0].
      constructor; [cbn [fst snd]; intros x Hx; apply MF; lia|].
      eapply Forall_impl; [| exact HM0]. intros [b k] Hb x Hx. apply HGR. exact (Hb x Hx).
    - unfold ZRF. rewrite Ews, Ehs, Elbs, Eout.
      pose proof (zrh_apartE _ _ _ _ _ _ _ HL) as HA0. unfold ZRF, DEFL_K6u in HA0.
      apply (Defl6_5_free.apart_all_shrink0 (sp - 528) 528); [exact HA0 | lia | lia | lia].
    - exact HRC.
    - intros x Hx Hi. apply (zrh_imgE _ _ _ _ _ _ _ HL x); [| exact Hi].
      unfold ZRF, DEFL_K6u in *. rewrite Ews, Ehs, Elbs, Eout in Hx. cbn [in_franges] in Hx |- *. lia.
    - exact (zrh_OE _ _ _ _ _ _ _ HL).
    - exact (zrh_S8E _ _ _ _ _ _ _ HL).
    - exact (zrh_S1E _ _ _ _ _ _ _ HL).
    - exact (zrh_strm1E _ _ _ _ _ _ _ HL).
    - exact (zrh_strm8E _ _ _ _ _ _ _ HL).
    - exact (zrh_HD2E _ _ _ _ _ _ _ HL).
    - exact (zrh_PV2E _ _ _ _ _ _ _ HL).
    - exact (zrh_PB1E _ _ _ _ _ _ _ HL). }
  assert (HZ : ZR6u m S p zp X).
  { unfold ZR6u, ds6u_windowA, ds6u_prevA, ds6u_headA, ds6u_arrays, ds6u_pendA. rewrite Epbl.
    repeat (split; [assumption|]). exact Zo. }
  destruct (DeflateBlock.Spec.invoke (LZ m S p zp X flush ra' SP regs HL' Hra HZ HRD HSAFE Hfl P10 P11 P2 P1))
    as (R & m' & Hms & HZ' & A10 & A2 & Hfr & BlockFrame & Hrod & Hrom & Hgr & Hk).
  exists R, m'. split; [exact Hms|]. split; [| split; [exact A10 | split; [exact A2 | exact Hfr]]].
  set (X' := fst (f X flush)) in *.
  destruct Hk as (Kws & Khs & Klbs & Kwl & Kpl & Khl & Kbl & Kin & Kout & Kao & Kol).
  rewrite Ews in Kws, Kwl, Kpl. rewrite Ehs in Khs, Khl. rewrite Elbs in Klbs, Kbl. rewrite Ein in Kin. rewrite Eout in Kout.
  destruct HZ' as (Zsc & Zar & Ztl & ZwA & ZpA & ZhA & ZbA & Zzs & Zzi & Zzo).
  assert (HFG : forall x, in_franges (ZRFo K S SP p zp X (Z.of_nat (length (cs_out_rev (ds_strm X'))))) x ->
                          in_franges (GDoE (ds_strm X')) x).
  { intros x Hx. unfold DeflKit6uE.GDoE. unfold ZRFo, DEFL_K6u, DEFL_FR6u, ds6_SIZE, zsl_SIZE in Hx |- *. rewrite Ews, Ehs, Elbs in Hx.
    cbn [in_franges] in Hx |- *. lia. }
  assert (HFF : forall x, in_franges (ZRFo K S SP p zp X (Z.of_nat (length (cs_out_rev (ds_strm X'))))) x ->
                          in_franges (DeflKit6uE.FdE S p zp ds sp DEFL_K6u) x).
  { intros x Hx. apply (GD_FdE _ _ _ _ _ _ _ _ _ _ _ HH). apply (GDo_GDE _ _ _ _ _ _ _ (ds_strm X')); [exact (HFG x Hx) | lia]. }
  split; [| split; [| exact (conj Kws (conj Khs Klbs))]].
  - unfold BR. unfold ds6u_pendA in ZbA. rewrite Kbl in ZbA.
    split; [exact Zsc|]. split; [exact Zar|]. split; [exact Ztl|]. split; [exact ZbA|]. split; [exact Kbl|].
    split; [eapply agree_out_trans; [exact HagF | exact (DeflateBlock.Spec.weaken BlockFrame HFF)]|].
    split; [intros x Hx; apply Hgr; exact (MS x Hx)|]. split; [intros x Hx; apply Hgr; exact (MP x Hx)|].
    intros x Hx. apply Hgr. exact (HGR0 x Hx).
  - unfold DeflKit6uE.RZE. unfold ds6u_windowA, ds6u_prevA, ds6u_headA in *.
    split; [exact ZwA|]. split; [exact ZpA|]. split; [exact ZhA|]. split; [exact Zzs|]. split; [exact Zzi|]. split; [exact Zzo|].
    split.
    + unfold DeflKit6uE.RZmiscE. split; [exact Hrod|]. split; [exact Hrom|].
      split; [eapply agree_out_trans; [eapply agree_out_weaken; [exact HAG | intros x Hx; eapply GDo_monoE; [exact Hx | lia]]
                                    | exact (DeflateBlock.Spec.weaken BlockFrame HFG)]|].
      split; [unfold DEFL_K6u; intros x Hx; apply Hgr; apply MF; exact Hx|].
      intros x Hx. apply Hgr. exact (HGR x Hx).
    + unfold DeflKit6uE.CSTE. rewrite Kin. repeat (split; [first [assumption | reflexivity | lia]|]). lia.
Qed.

 

 
Definition lz_arm6uE (RM : (word -> option byte) -> Prop) (entry : Z) (f : deflate_state -> Z -> deflate_state * block_state)
           (SAFE : deflate_state -> Z -> Prop) : Prop :=
  exists K, 0 <= K <= DEFL_K6u - DEFL_FR6u /\ lz_contract6uE RM entry K f SAFE.

Lemma lz_arm6u_slowE : forall RM SAFE, deflate_slow_run6uE RM SAFE -> lz_arm6uE RM AddrUS.f_deflate_slow deflate_slow SAFE.
Proof. intros RM SAFE H. exists DSLOW_FRAME6u. split; [unfold DSLOW_FRAME6u, DEFL_K6u, DEFL_FR6u; lia | exact H]. Qed.

Lemma lz_arm6u_huffE : forall RM SAFE, deflate_huff_run6uE RM SAFE -> lz_arm6uE RM AddrUS.f_deflate_huff deflate_huff SAFE.
Proof. intros RM SAFE H. exists DHUFF_FRAME6u. split; [unfold DHUFF_FRAME6u, DEFL_K6u, DEFL_FR6u; lia | exact H]. Qed.

Lemma lz_arm6u_rleE : forall RM SAFE, deflate_rle_run6uE RM SAFE -> lz_arm6uE RM AddrUS.f_deflate_rle deflate_rle SAFE.
Proof. intros RM SAFE H. exists DRLE_FRAME6u. split; [unfold DRLE_FRAME6u, DEFL_K6u, DEFL_FR6u; lia | exact H]. Qed.

 
Local Ltac lz_hop LZC hop Hms1 Hfr1 HRG regs0 :=
  let R := fresh "R" in let m' := fresh "m'" in let Hms := fresh "Hms" in let HDI' := fresh "HDI'" in
  let A10 := fresh "A10" in let A2 := fresh "A2" in let Hfr := fresh "Hfr" in
  let R' := fresh "R'" in let Hms' := fresh "Hms'" in let Hfr' := fresh "Hfr'" in let Hall := fresh "Hall" in
  destruct LZC as (R & m' & Hms & HDI' & A10 & A2 & Hfr);
  symex_pc_lit_in Hms;
  destruct (hop R m') as (R' & Hms' & Hfr');
  assert (Hall : forall r : reg, reg_in r LZ_CLOB = false -> getr R' r = getr regs0 r)
    by (let r := fresh "r" in let Hr := fresh "Hr" in
        intros r Hr; rewrite Hfr' by reflexivity; rewrite (Hfr r Hr); apply Hfr1; eapply reg_in_sub; [| exact Hr]; reflexivity);
  exists R', m'; split; [exact (msteps_trans _ _ _ _ Hms1 (msteps_trans _ _ _ _ Hms Hms'))|];
  split; [exact HDI'|];
  split; [rewrite Hfr' by reflexivity; exact A10|];
  split; [apply (HREGS_viaE _ _ _ HRG Hall); reflexivity | exact Hall].

 
Lemma call_stratE : forall STS FAS SLS HUS RLS regs m1 m X,
  lz_arm6uE ROM AddrUS.f_deflate_stored deflate_stored STS ->
  lz_arm6uE ROM AddrUS.f_deflate_fast deflate_fast FAS ->
  lz_arm6uE ROM AddrUS.f_deflate_slow deflate_slow SLS ->
  lz_arm6uE ROM AddrUS.f_deflate_huff deflate_huff HUS ->
  lz_arm6uE ROM AddrUS.f_deflate_rle deflate_rle RLS ->
  DIE m1 m X -> HREGSE regs -> getr regs 11 = zw flush ->
  0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 -> strat_safe STS FAS SLS HUS RLS X flush ->
  rom_clear m1 AddrUS.img_lo AddrUS.a___init_ssp_1 ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xe44)) : word) m s6u_rom) (mkst R ((waddr! (AddrUS.f_deflate + 0xec8)) : word) m' s6u_rom)
    /\ DIE m1 m' (fst (run_compress_func X flush))
    /\ getr R 10 = zw (bs_code (snd (run_compress_func X flush)))
    /\ HREGSE R
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r).
Proof.
  intros STS FAS SLS HUS RLS regs m1 m X AST AFA ASL AHU ARL HDI HRG P11 Hlv Hsg HCS HR1.
  pose proof (DeflateBlock.Strategy.choose STS FAS SLS HUS RLS X flush HCS) as Choice. clear HCS.
  destruct Choice as [(L0 & HCS & Result) | (L0 & More)].
  - rewrite Result. apply Z.eqb_eq in L0.
    destruct (call_blk_storedE regs m1 m X HDI HRG P11 L0) as (R1 & Hms1 & HRG1 & A10 & A11 & A2 & A1 & Hfr1).
    destruct AST as (K & HK & HC).
    lz_hop (call_lzuE _ K _ _ ((waddr! (AddrUS.f_deflate + 0xe74)) : word) HC HK ltac:(apply ret_ok_even; reflexivity)
              R1 m1 m X HDI HCS A10 A11 A2 A1) hop_ea4E Hms1 Hfr1 HRG regs.
  - apply Z.eqb_neq in L0.
    destruct More as [(S2 & HCS & Result) | (S2 & More)].
    + rewrite Result. apply Z.eqb_eq in S2.
      destruct (call_blk_huffE regs m1 m X HDI HRG P11 ltac:(lia) S2) as (R1 & Hms1 & HRG1 & A10 & A11 & A2 & A1 & Hfr1).
      destruct AHU as (K & HK & HC).
      lz_hop (call_lzuE _ K _ _ ((waddr! (AddrUS.f_deflate + 0xe68)) : word) HC HK ltac:(apply ret_ok_even; reflexivity)
                R1 m1 m X HDI HCS A10 A11 A2 A1) hop_e98E Hms1 Hfr1 HRG regs.
    + apply Z.eqb_neq in S2.
      destruct More as [(S3 & HCS & Result) | (S3 & More)].
      * rewrite Result. apply Z.eqb_eq in S3.
        destruct (call_blk_rleE regs m1 m X HDI HRG P11 ltac:(lia) S3) as (R1 & Hms1 & HRG1 & A10 & A11 & A2 & A1 & Hfr1).
        destruct ARL as (K & HK & HC).
        lz_hop (call_lzuE _ K _ _ ((waddr! (AddrUS.f_deflate + 0xe94)) : word) HC HK ltac:(apply ret_ok_even; reflexivity)
                  R1 m1 m X HDI HCS A10 A11 A2 A1) hop_ec4E Hms1 Hfr1 HRG regs.
      * apply Z.eqb_neq in S3.
        destruct (call_blk_cfgE regs m1 m X HDI HRG ltac:(lia) ltac:(lia) S2 S3 HR1) as (R1 & Hms1 & HRG1 & A10 & A11 & A2 & A1 & Hfr1).
        assert (Hall : forall (R2 : bvmap 5 word), (forall r : reg, reg_in r LZ_CLOB = false -> getr R2 r = getr R1 r) ->
                       forall r : reg, reg_in r LZ_CLOB = false -> getr R2 r = getr regs r).
        { intros R2 Hfr2 r Hr. rewrite (Hfr2 r Hr). apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity. }
        unfold cfg6u_fn in Hms1. rewrite (proj2 (Z.eqb_neq _ _) L0) in Hms1. cbv iota in Hms1.
        destruct More as [(L3 & HCS & Result) | (L3 & HCS & Result)];
          rewrite L3 in Hms1; rewrite Result.
        -- destruct AFA as (K & HK & HC).
           destruct (call_lzuE _ K _ _ ((waddr! (AddrUS.f_deflate + 0xec8)) : word) HC HK ltac:(apply ret_ok_even; reflexivity)
                       R1 m1 m X HDI HCS A10 A11 A2 A1) as (R2 & m2 & Hms2 & HDI2 & B10 & B2 & Hfr2).
           exists R2, m2. split; [exact (msteps_trans _ _ _ _ Hms1 Hms2)|]. split; [exact HDI2|]. split; [exact B10|].
           split; [apply (HREGS_viaE _ _ _ HRG (Hall R2 Hfr2)); reflexivity | exact (Hall R2 Hfr2)].
        -- destruct ASL as (K & HK & HC).
           destruct (call_lzuE _ K _ _ ((waddr! (AddrUS.f_deflate + 0xec8)) : word) HC HK ltac:(apply ret_ok_even; reflexivity)
                       R1 m1 m X HDI HCS A10 A11 A2 A1) as (R2 & m2 & Hms2 & HDI2 & B10 & B2 & Hfr2).
           exists R2, m2. split; [exact (msteps_trans _ _ _ _ Hms1 Hms2)|]. split; [exact HDI2|]. split; [exact B10|].
           split; [apply (HREGS_viaE _ _ _ HRG (Hall R2 Hfr2)); reflexivity | exact (Hall R2 Hfr2)].
Qed.

 

Local Ltac zhdr_case Hwb Hss :=
  rewrite (zhdr15_val _ Hwb Hss);
  repeat match goal with
         | |- context [?a <=? ?b] => destruct (Z.leb_spec a b)
         | |- context [?a <? ?b] => destruct (Z.ltb_spec a b)
         | |- context [?a =? ?b] => destruct (Z.eqb_spec a b)
         end;
  cbn [orb]; first [reflexivity | lia].

Lemma init_blk_gE : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs ->
  ds_wrap X = 1 -> ds_w_bits X = 15 -> 0 <= ds_strategy X <= 4 -> 0 <= ds_level X <= 9 -> ds_strstart X = 0 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x174)) : word) m s6u_rom) (mkst R ((waddr! AddrUS.f_putShortMSB) : word) m s6u_rom)
    /\ HREGSE R /\ getr R 10 = zw S /\ getr R 11 = zw (zhdr X) /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0x204)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hwr Hwb Hstr Hlv Hss. open_diE HDI. open_hregsE HRG.
  sc_cellE Hsc ds6u_wrap C48. rewrite Hwr in C48. sc_cellE Hsc ds6u_w_bits C84. rewrite Hwb in C84.
  sc_cellE Hsc ds6u_strategy C200. sc_cellE Hsc ds6u_level C196.
  sc_cellE Hsc ds6u_strstart C172. rewrite Hss in C172.
  destruct (Z.leb_spec 2 (ds_strategy X)) as [S2|S2].
  -  
    assert (Ez : zhdr X = 30721) by (zhdr_case Hwb Hss). rewrite Ez.
    runE 60%nat [false; true] [RVal (ELit 1); RVal (ELit 15); RVal (EVar 36); RVal (ELit 0)] [(36%nat, 2 ^ 31)] [ds_strategy X].
    ex1E. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1E HR Hfr|]). fr_weak Hfr.
  - destruct (Z.ltb_spec (ds_level X) 2) as [L2|L2].
    + assert (Ez : zhdr X = 30721) by (zhdr_case Hwb Hss). rewrite Ez.
      runE 60%nat [false; false; false] [RVal (ELit 1); RVal (ELit 15); RVal (EVar 36); RVal (EVar 37); RVal (ELit 0)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31)] [ds_strategy X; ds_level X].
      ex1E. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1E HR Hfr|]). fr_weak Hfr.
    + destruct (Z.ltb_spec (ds_level X) 6) as [L6|L6].
      * assert (Ez : zhdr X = 30814) by (zhdr_case Hwb Hss). rewrite Ez.
        runE 60%nat [false; false; true; false] [RVal (ELit 1); RVal (ELit 15); RVal (EVar 36); RVal (EVar 37); RVal (ELit 0)]
          [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31)] [ds_strategy X; ds_level X].
        ex1E. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1E HR Hfr|]). fr_weak Hfr.
      * destruct (Z.eqb_spec (ds_level X) 6) as [E6|E6].
        -- assert (Ez : zhdr X = 30876) by (zhdr_case Hwb Hss). rewrite Ez.
           runE 60%nat [false; false; true; true; true] [RVal (ELit 1); RVal (ELit 15); RVal (EVar 36); RVal (EVar 37); RVal (ELit 0)]
             [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31)] [ds_strategy X; ds_level X].
           ex1E. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1E HR Hfr|]). fr_weak Hfr.
        -- assert (Ez : zhdr X = 30938) by (zhdr_case Hwb Hss). rewrite Ez.
           runE 60%nat [false; false; true; true; false] [RVal (ELit 1); RVal (ELit 15); RVal (EVar 36); RVal (EVar 37); RVal (ELit 0)]
             [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31)] [ds_strategy X; ds_level X].
           ex1E. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1E HR Hfr|]). fr_weak Hfr.
Qed.



Lemma hdr_stg_equE : forall X, ds_pending X = 0 -> ds_w_bits X = 15 -> ds_strstart X = 0 ->
  set_status (set_strm (Defl6u_3E.psm_stE X 120 (zhdr X)) (cset_adler (ds_strm (Defl6u_3E.psm_stE X 120 (zhdr X))) 1)) 113 = hdr_stg X.
Proof.
  intros X Hp Hw Hs. unfold hdr_stg, zl_s3, zl_s2, zl_s1. rewrite (zhdr15_hi X Hw Hs), Hs. cbn [Z.eqb negb].
  unfold Defl6u_3E.psm_stE, put_byte, adler32_init, BUSY_STATE. cbv zeta. dsred. rewrite Hp.
  remember (zhdr X) as h eqn:Eh. clear Eh. destruct X. reflexivity.
Qed.

End Walk.
End FXG.
