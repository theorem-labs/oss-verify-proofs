From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem TreeMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require FillWin6uA SetDict6uB SetDict6uC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require Import SetDict6uM SetDict6uN.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import FillWin6aA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import FillWinF6aK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FillWinF6aG. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require SetDict6aA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import SetDict6aB.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Local Ltac sd_frame_acc :=
  lazymatch goal with
  | |- acc_in _ (zw ?E, _) => match goal with H : rng _ ?b 200 |- _ => lazymatch E with context [b] => fwf_acc_by H end end
  end.
Local Ltac symexF_acc_hook0 ::= first [ sd_frame_acc | fwf_hook ].

Lemma disj_iv : forall a n b k, 0 < n -> 0 < k -> (forall x, b <= x < b + k -> ~ (a <= x < a + n)) ->
  a + n <= b \/ b + k <= a.
Proof.
  intros a n b k Hn Hk H. destruct (Z.le_gt_cases (a + n) b) as [L|L]; [left; exact L|].
  destruct (Z.le_gt_cases (b + k) a) as [L2|L2]; [right; exact L2|].
  exfalso. apply (H (Z.max a b)); lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section SDC.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state).
Variable ROM : (word -> option byte) -> Prop.
Variable RNG : footprint.
Hypothesis HFW : fw_pre s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc FW_STK mem S sp p zp ds.
Hypothesis HF : FWF RNG S sp p zp ds.
Hypothesis Hwrap0 : ds_wrap ds = 0.
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6a ROM.
Hypothesis HUB : FillWin6uA.ub_pre S p zp.
Hypothesis HSHW : SHW S p zp ds sp mem.
Hypothesis HAM : FWAM S p zp ds sp.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis AMEMSET : asan_memset_run6aFk.
Hypothesis ADLERF : adler32_run6aF.
Hypothesis CRCF : crc32_run6aF.
Hypothesis HINP : 0 < zp_in zp \/ arr_len (cs_input (ds_strm ds)) = 0.

Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation LFW := (FillWin6aA.LF S sp p ds).
Hypothesis HLFimg : forall x, in_franges LFW x -> IMG6A_LO <= x < IMG6A_HI -> False.
Hypothesis HFRimg : forall x, sp <= x < sp + 200 -> IMG6A_LO <= x < IMG6A_HI -> False.
Hypothesis HFRap : disj_franges (SetDict6aA.RGS S p zp ds) sp 200.
Hypothesis HFRb : sp + 304 <= 2 ^ 47.
Hypothesis HFR : rng RNG sp 200.
Hypothesis H192 : cell s6a_segs mem (sp + 192) 8 strm.

Local Abbreviation SRI := (SetDict6aA.SRI mem S sp p zp ds ROM).
Local Abbreviation SC := (SetDict6aA.SC ds).
Local Abbreviation OI := (SetDict6uC.OI ds).
Local Abbreviation IINV := (SetDict6uB.IINV ds).
Local Abbreviation IREGSA := (SetDict6aB.IREGSA p).
Local Abbreviation sslots := (SetDict6aA.sslots sp).
Local Abbreviation SHW_SRI := (SetDict6aA.SHW_SRI mem S sp p zp ds ROM HFW HSHW HAM HLFimg HFRimg).
Local Abbreviation sd_fw :=
  (SetDict6aA.sd_fw mem S sp p zp ds ROM RNG HFW HF Hwrap0 HD2 PV2 ROM_local HUB HSHW HAM AMEMCPY AMEMSET ADLERF CRCF
                    HINP HLFimg HFRimg).
Local Abbreviation SRI_strstart := (SetDict6aA.SRI_strstart mem S sp p zp ds ROM HFW HD2 PV2 ROM_local HLFimg HFRimg).
Local Abbreviation SRI_lookahead := (SetDict6aA.SRI_lookahead mem S sp p zp ds ROM HFW HD2 PV2 ROM_local HLFimg HFRimg).
Local Abbreviation SRI_frame :=
  (SetDict6aA.SRI_frame mem S sp p zp ds ROM HFW HD2 PV2 ROM_local HLFimg HFRimg HFRap HFRb).
Local Abbreviation sslots_agree := (SetDict6aA.sslots_agree mem S sp p zp ds HFW HFRb).
Local Abbreviation LFW_frame := (SetDict6aA.LFW_frame mem S sp p zp ds HFW HFRap).
Local Abbreviation is_loopA :=
  (SetDict6aB.is_loopA mem S sp p zp ds ROM RNG HFW HF HD2 PV2 ROM_local HUB HSHW HAM HLFimg HFRimg).

Local Ltac open_fw := open_fwpre HFW; unfold FW_STK in *.
Local Ltac apart i j := apart_of HFW i j.
Local Ltac regkeep Hfr := lazymatch goal with |- getr _ ?r = _ => rewrite (Hfr r eq_refl) end.

Definition TSL (wv : Z) : list (Z * Z) :=
  [(88, S + 5932); (96, (S + 48) / 2 ^ 3 + 2147450880); (104, wv); (112, S + 48)].
Definition LSL : list (Z * Z) :=
  [(120, (S + 96) / 2 ^ 3 + 2147450880); (128, (S + 144) / 2 ^ 3 + 2147450880); (136, S + 88); (144, S + 112);
   (152, S + 120); (160, S + 140); (168, S + 96); (176, S + 144); (184, S + 180)].

Lemma frame_aparts : (S + 5968 <= sp \/ sp + 200 <= S) /\ (strm + 112 <= sp \/ sp + 200 <= strm)
  /\ (PV + 2 * ws <= sp \/ sp + 200 <= PV) /\ (HD + 2 * hs <= sp \/ sp + 200 <= HD).
Proof.
  open_fw.
  split; [apply disj_iv; [lia | lia | intros x Hx Hi; apply (HFRap x Hx); unfold SetDict6aA.RGS, dsl_SIZE; cbn; lia]|].
  split; [apply disj_iv; [lia | lia | intros x Hx Hi; apply (HFRap x Hx); unfold SetDict6aA.RGS, zsl_SIZE; cbn; lia]|].
  split; [apply disj_iv; [lia | lia | intros x Hx Hi; apply (HFRap x Hx); unfold SetDict6aA.RGS; cbn; lia]|].
  apply disj_iv; [lia | lia | intros x Hx Hi; apply (HFRap x Hx); unfold SetDict6aA.RGS; cbn; lia].
Qed.

Lemma slot192 : forall m s, SRI m s -> cell s6a_segs m (sp + 192) 8 strm.
Proof.
  intros m s (_ & Hag & _). open_fw.
  eapply (cell_agree_out s6a_segs (SetDict6aA.LFF S sp p ds) mem m); [exact Hag | | lia | cbn; lia | exact H192].
  intros x Hx HL. unfold SetDict6aA.LFF in HL. cbn [in_franges] in HL.
  destruct HL as [HL|[HL|HL]]; [cbn in Hx; lia | cbn in Hx; lia | exact (LFW_frame x ltac:(cbn in Hx; lia) HL)].
Qed.

Local Ltac open_sl H :=
  let H' := fresh "HSl" in pose proof H as H';
  unfold TSL, LSL in H'; cbn [SetDict6aA.sslots] in H';
  repeat match type of H' with
         | ?A /\ ?B => let C := fresh "SL" in destruct H' as [C H']; unfold cell in C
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
Local Ltac fwa_lia ::=
  first [ (keep_arith; first [lia | Z.div_mod_to_equations; lia])
        | lia
        | Z.div_mod_to_equations; lia
        | match goal with H : hidden ?P |- _ =>
            solve [ let H' := fresh "UH" in pose proof (H : P) as H'; first [lia | Z.div_mod_to_equations; lia] ] end ].
Local Ltac div_lia :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           repeat match goal with H : hidden ((0 <= _ /\ _ <= 2147450880) \/ _) |- _ => unfold hidden in H end;
           Z.div_mod_to_equations; lia) ].

Local Ltac sc_close :=
  lazymatch goal with
  | |- acc_in _ _ => symexF_acc
  | _ =>
  cbn [fam] in *; change (2 ^ 1) with 2 in *;
  first [ assumption | (keep_arith; first [lia | Z.div_mod_to_equations; lia]) | fam_bounds | sh_rd | symex_read_auto | fwa_rd | symex_sok_auto | symex_store_auto | zcond_close
        | (keep_arith; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia;
           repeat (rewrite Z.mod_small by lia); lia)
        | rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | div_lia
        | fwa_unhide; lia
        | fwa_lia ]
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
Local Ltac runC_tail := lazymatch goal with |- acc_in _ _ => idtac | _ => fwf_clear end.
Local Ltac acc_open := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn.
Local Ltac sc_open := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sc_closeC := lazymatch goal with |- context [_ / 2 ^ 3] => idtac | |- _ => symex_auto end.
Local Ltac runC_open s fuel dirs rdv0 pins0 vb pvx :=
  let pins := eval vm_compute in pins0 in
  let rdv := eval vm_compute in rdv0 in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs sdCA fuel dirs rdv pins vb NoRegions
      (S :: sp :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) NoVals
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.

Local Ltac runC s fuel dirs rdv0 pins0 vb pvx :=
  let pins := eval vm_compute in pins0 in
  let rdv := eval vm_compute in rdv0 in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF s6a_segs sdCA fuel dirs rdv pins vb NoRegions
      (S :: sp :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) NoVals
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | _ => fwf_clear end
  end.

Local Ltac prepC m s HRI :=
  open_fw; FillWin6uA.open_ub HUB;
  let Hz := fresh "Hz" in let Hgr := fresh "Hgr" in let MS0 := fresh "MS0" in let MZ0 := fresh "MZ0" in
  pose proof HRI as (Hz & _ & Hgr & _);
  pose proof (fp_mapS _ _ _ _ _ _ _ _ _ _ _ HFW) as MS0;
  pose proof (fp_mapZ _ _ _ _ _ _ _ _ _ _ _ HFW) as MZ0;
  assert (MS : mapped m S dsl_SIZE) by (intros x Hx; apply Hgr, MS0, Hx);
  assert (MZ : mapped m strm zsl_SIZE) by (intros x Hx; apply Hgr, MZ0, Hx); clear MS0 MZ0;
  unfold mapped, dsl_SIZE, zsl_SIZE in MS, MZ;
  let SH := fresh "SH" in pose proof (SHW_SRI m s HRI) as SH;
  let RTC := fresh "RTC" in let TB := fresh "TB" in let SSS := fresh "SSS" in let SSW := fresh "SSW" in
  let SSP := fresh "SSP" in let SSH := fresh "SSH" in let SSZ := fresh "SSZ" in
  destruct SH as (RTC & TB & SSS & SSW & SSP & SSH & SSZ & _); unfold dsl_SIZE, zsl_SIZE in SSS, SSZ;
  clear RTC TB;
  let AMB := fresh "AMB" in pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB;
  let AMS := fresh "AMS" in let AMW := fresh "AMW" in let AMP := fresh "AMP" in let AMH := fresh "AMH" in
  let AMZ := fresh "AMZ" in
  pose proof HAM as (AMS & AMW & AMP & AMH & AMZ & _);
  unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE, zsl_SIZE in AMS, AMW, AMP, AMH, AMZ;
  let FA1 := fresh "FA" in let FA2 := fresh "FA" in let FA3 := fresh "FA" in let FA4 := fresh "FA" in
  pose proof frame_aparts as (FA1 & FA2 & FA3 & FA4).

Local Abbreviation shE k := (EAdd (EShr (EAdd (EVar 32) (ELit k)) 3) (ELit 2147450880)) (only parsing).
Local Abbreviation SE k := (EAdd (EVar 32) (ELit k)) (only parsing).

Definition oe_clob : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17]%bv.

Lemma oh_entryA : forall regs m s,
  SRI m s -> SC s -> OI s -> SREGS S sp regs -> getr regs 12 = zw (ds_lookahead s) -> sslots m LSL ->
  3 <= ds_lookahead s ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflateSetDictionary + 0x3c0)) : word) m s6a_rom)
              (mkst R ((waddr! (AddrA.f_deflateSetDictionary + 0x444)) : word) m s6a_rom)
    /\ SREGS S sp R /\ IREGSA R s (ds_strstart s) (ds_lookahead s - 2)
    /\ IINV s (ds_strstart s) (ds_lookahead s - 2)
    /\ (forall r : reg, reg_in r oe_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m s HRI HK (HW & Hih & Hbs & Hq & _) HSR H12 HSL H3. prepC m s HRI. open_wf HW.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  pose proof HSR as (P2 & P8 & P9 & P18 & P19 & P20 & P21 & P22 & P23 & P24 & P25 & P26 & P27).
  assert (HIV : IINV s (ds_strstart s) (ds_lookahead s - 2)).
  { unfold SetDict6uB.IINV.
    split; [exact Vhshift|]. split; [exact Vhmask|]. split; [exact Vwmask|]. split; [first [(keep_arith; lia) | lia]|]. split; [first [(keep_arith; lia) | lia]|].
    split; [exact Hih|]. split; [exact (wf_wb _ _ _ HW)|]. split; [exact (wf_pb _ _ _ HW) | exact (wf_hb _ _ _ HW)]. }
  cellS Hz dsl_strstart C172. cellS Hz dsl_hash_shift C144. cellS Hz dsl_window C96. cellS Hz dsl_hash_mask C140.
  cellS Hz dsl_head C120. cellS Hz dsl_prev C112. cellS Hz dsl_w_mask C88. cellS Hz dsl_ins_h C128.
  unfold cell in C172, C144, C96, C140, C120, C112, C88, C128.
  open_sl HSL.
  fwa_hide.
  runC_open s 40%nat [false; false; false; false; false; false; false; false]
    [RVal (ELit 0); RVal (shE 144); RVal (ELit 0); RVal (EVar 41); RVal (shE 96); RVal (ELit 0); RVal (ELit 0);
     RVal (SE 144); RVal (EVar 44); RVal (SE 96); RVal (EVar 34); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0);
     RVal (SE 140); RVal (EVar 45); RVal (SE 120); RVal (EVar 36); RVal (SE 112); RVal (EVar 35); RVal (ELit 0);
     RVal (SE 88); RVal (EVar 46); RVal (EVar 43)]
    (SPA ++ [(12, EVar 42)])
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
     (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 65537); (42%nat, 65537); (43%nat, 65536);
     (44%nat, 32); (45%nat, 65536); (46%nat, 32768)]
    [ds_strstart s; ds_lookahead s; ds_ins_h s; ds_hash_shift s; ds_hash_mask s; ds_w_mask s].
    6: acc_open. 25-29: (try symexF_acc; runC_tail). 20-24: (try symexF_acc; runC_tail). 19: (try symexF_acc; runC_tail). 18: (try symexF_acc; runC_tail).
    15-17: (try symexF_acc; runC_tail). 12-14: (try symexF_acc; runC_tail). 10-11: (try symexF_acc; runC_tail). 8-9: (try symexF_acc; runC_tail). 6-7: (try symexF_acc; runC_tail). 5: (ob_rg; runC_tail). 4: (ob_fb; runC_tail). 3: (ob_vb; runC_tail).
    2: (ob_pins; runC_tail). 1: sc_open. 27-32: (symex_auto; runC_tail). 20-26: (symex_auto; runC_tail). 18-19: (symex_auto; runC_tail). 16-17: (symex_auto; runC_tail).
    12-15: (symex_auto; runC_tail). 8-11: (symex_auto; runC_tail). 4-7: (symex_auto; runC_tail). 1-3: (symex_auto; runC_tail).
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => runC_tail end).
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  fwa_unhide.
  lazymatch goal with HR : regs_ok _ _ ?R, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [eapply SREGS_via; [exact HSR | exact Hfr | reflexivity]|];
    split;
    [ unfold SetDict6aB.IREGSA; repeat match goal with |- _ /\ _ => split end;
      let Ax := fresh "Ax" in lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as Ax end;
      rewrite Ax; rewrite ?szwrap32_small by lia; first [reflexivity | f_equal; lia]
    | split; [exact HIV | fr_weak Hfr] ]
  end.
Qed.

Lemma oh_exitA : forall regs m s v,
  SRI m s -> SC s -> SREGS S sp regs -> getr regs 13 = zw v -> 0 <= v <= 65536 ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflateSetDictionary + 0x4d0)) : word) m s6a_rom)
                 (mkst R ((waddr! AddrA.f_fill_window) : word) m' s6a_rom)
    /\ SRI m' (set_lookahead (set_strstart s v) 2)
    /\ getr R 1 = ((waddr! (AddrA.f_deflateSetDictionary + 0x52c)) : word) /\ getr R 10 = zw S
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r)
    /\ agree_out [(S + 172, 4); (S + 180, 4)] m m'.
Proof.
  intros regs m s v HRI HK HSR O13 Hv. prepC m s HRI.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  pose proof HSR as (P2 & P8 & P9 & P18 & P19 & P20 & P21 & P22 & P23 & P24 & P25 & P26 & P27).
  fwa_hide.
  runC_open s 12%nat [false; false] [RVal (ELit 0); RVal (ELit 0)]
    (SPA ++ [(13, EVar 41)])
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
     (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 65537)]
    [v].
    6: (ob_acc; runC_tail). 5: (ob_rg; runC_tail). 4: (ob_fb; runC_tail). 3: (ob_vb; runC_tail).
    2: (ob_pins; runC_tail). 1: (ob_sc; runC_tail).
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => runC_tail end).
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  fwa_unhide.
  lazymatch goal with HR : regs_ok _ _ ?R, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    eexists R, _; split; [exact Hms|];
    split;
    [ apply SRI_lookahead; [apply SRI_strstart; [exact HRI | exact HK]|];
      unfold SetDict6aA.SC, FillWin6aA.CSTL in HK |- *; dsred; clear - HK; tauto |];
    let A1 := fresh "A1" in let A10 := fresh "A10" in
    symex_reg HR (1%bv : reg) as A1; symex_reg HR (10%bv : reg) as A10;
    split; [rewrite A1; apply bv_eq; vm_compute; reflexivity|]; split; [exact A10|];
    split; [fr_weak Hfr|];
    repeat (apply agree_out_wbytes; [| rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                     | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat];
                                       repeat first [apply sub_franges_here; lia | apply sub_franges_later]]);
    apply agree_out_refl
  end.
Qed.

Lemma oh_checkA : forall regs m s,
  SRI m s -> SC s -> fw_wf ws hs s -> SREGS S sp regs -> sslots m LSL ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflateSetDictionary + 0x52c)) : word) m s6a_rom)
              (mkst R (if 3 <=? ds_lookahead s then ((waddr! (AddrA.f_deflateSetDictionary + 0x3c0)) : word)
                       else ((waddr! (AddrA.f_deflateSetDictionary + 0x5c0)) : word)) m s6a_rom)
    /\ getr R 12 = zw (ds_lookahead s) /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r [10; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m s HRI HK HW HSR HSL. prepC m s HRI. open_wf HW.
  pose proof HSR as (P2 & P8 & P9 & P18 & P19 & P20 & P21 & P22 & P23 & P24 & P25 & P26 & P27).
  cellS Hz dsl_lookahead C180. unfold cell in C180.
  pose proof (slot192 m s HRI) as S192. unfold cell in S192.
  open_sl HSL.
  fwa_hide.
  destruct (Z.leb_spec 3 (ds_lookahead s)) as [L3|L3].
  - runC_open s 12%nat [false; true] [RVal (ELit 0); RVal (SE 180); RVal (EVar 41); RVal (EVar 37)]
      SPA
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 65537)]
      [ds_lookahead s].
    6: (ob_acc; runC_tail). 5: (ob_rg; runC_tail). 4: (ob_fb; runC_tail). 3: (ob_vb; runC_tail).
    2: (ob_pins; runC_tail). 1: (ob_sc; runC_tail).
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => runC_tail end).
    1: try solve [sc_close].
    1: try solve [sc_close].
    1: try solve [sc_close].
    1: try solve [sc_close].
    1: try solve [sc_close].
    fwa_unhide.
    lazymatch goal with HR : regs_ok _ _ ?R, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact Hms|];
      let A12 := fresh "A12" in let A10 := fresh "A10" in
      symex_reg HR (12%bv : reg) as A12; symex_reg HR (10%bv : reg) as A10;
      split; [rewrite A12; rewrite ?szwrap32_small by lia; reflexivity|];
      split; [rewrite A10; reflexivity | fr_weak Hfr]
    end.
  - runC_open s 12%nat [false; false] [RVal (ELit 0); RVal (SE 180); RVal (EVar 41); RVal (EVar 37)]
      SPA
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 65537)]
      [ds_lookahead s].
    6: (ob_acc; runC_tail). 5: (ob_rg; runC_tail). 4: (ob_fb; runC_tail). 3: (ob_vb; runC_tail).
    2: (ob_pins; runC_tail). 1: (ob_sc; runC_tail).
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => runC_tail end).
    1: try solve [sc_close].
    1: try solve [sc_close].
    1: try solve [sc_close].
    1: try solve [sc_close].
    1: try solve [sc_close].
    fwa_unhide.
    lazymatch goal with HR : regs_ok _ _ ?R, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact Hms|];
      let A12 := fresh "A12" in let A10 := fresh "A10" in
      symex_reg HR (12%bv : reg) as A12; symex_reg HR (10%bv : reg) as A10;
      split; [rewrite A12; rewrite ?szwrap32_small by lia; reflexivity|];
      split; [rewrite A10; reflexivity | fr_weak Hfr]
    end.
Qed.

End SDC.
End FXG.
