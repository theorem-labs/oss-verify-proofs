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
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require FillWin6uA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require SetDict6uB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require SetDict6uC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import SetDict6uM SetDict6uN.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWin6aA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWinF6aK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SetDict6aA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SetDict6aAfw. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SetDict6aC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ReadBufB6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import SetDict6aB.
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
Local Ltac sd_frame_acc :=
  lazymatch goal with
  | |- acc_in _ (zw ?E, _) => match goal with H : rng _ ?b 184 |- _ => lazymatch E with context [b] => fwf_acc_by H end end
  end.
Local Ltac symexF_acc_hook0 ::= first [ sd_frame_acc | fwf_hook ].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma cell_wo_spp0 : forall (m : word -> option byte) (sp c : Z) v bs,
  cell s6a_segs m (sp + c) 8 v -> 0 <= sp -> sp + 184 <= 2 ^ 64 -> length bs = 8%nat ->
  (8 <=? c) && (c + 8 <=? 184) = true ->
  cell s6a_segs (wbytes m (zw sp) bs) (sp + c) 8 v.
Proof using .
  intros m sp c v bs Hc Hsp0 Hsp Hl Hb. rewrite !Bool.andb_true_iff, !Z.leb_le in Hb.
  apply cell_write_other; [exact Hc | lia | cbn; lia | lia | rewrite Hl; cbn; lia | rewrite Hl; cbn; lia].
Qed.

End FXG.

Local Ltac frame_towerD H0 H1 :=
  lazymatch goal with
  | |- cell _ (wbytes ?m (zw (?s + ?d)) ?bs) (?s + ?c) 8 ?v =>
      tryif constr_eq c d then (apply (SetDict6aA.cell_ws_spp m s c v); [exact H0 | exact H1 | reflexivity])
      else (apply (SetDict6aA.cell_wo_spp m s c d v bs);
            [frame_towerD H0 H1 | exact H0 | exact H1 | apply length_Z_to_le_bytes | reflexivity])
  | |- cell _ (wbytes ?m (zw ?s) ?bs) (?s + ?c) 8 ?v =>
      apply (cell_wo_spp0 m s c v bs); [frame_towerD H0 H1 | exact H0 | exact H1 | apply length_Z_to_le_bytes | reflexivity]
  | _ => assumption
  end.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section SDD.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state).
Variable ROM : (word -> option byte) -> Prop.
Variable RNG : footprint.
Hypothesis HFW : fw_pre s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc FW_STK mem S sp p zp ds.
Hypothesis HF : FWF RNG S sp p zp ds.
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6a ROM.
Hypothesis HUB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.ub_pre S p zp.
Hypothesis HSHW : SHW S p zp ds sp mem.
Hypothesis HAM : FWAM S p zp ds sp.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis AMEMSET : asan_memset_run6aFk.
Hypothesis HUBT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.UBT S p.
Hypothesis HINP : 0 < zp_in zp \/ arr_len (cs_input (ds_strm ds)) = 0.
Hypothesis RBUF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.read_buf_run6aF.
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
Hypothesis HFRap : disj_franges (SetDict6aA.RGS S p zp ds) sp 184.
Hypothesis HFRb : sp + 288 <= 2 ^ 47.
Hypothesis HFR : rng RNG sp 184.
Hypothesis H160 : cell s6a_segs mem (sp + 160) 8 strm.
Hypothesis H168 : cell s6a_segs mem (sp + 168) 8 S.
Hypothesis H176 : cell s6a_segs mem (sp + 176) 8 (S + 172).
Hypothesis HFRm : mapped mem sp 184.

Local Abbreviation SRI := (SetDict6aA.SRI mem S sp p zp ds ROM).
Local Abbreviation SC := (SetDict6aA.SC ds).
Local Abbreviation OI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SetDict6uC.OI ds).
Local Abbreviation IINV := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SetDict6uB.IINV ds).
Local Abbreviation IREGSA := (SetDict6aB.IREGSA p).
Local Abbreviation sslots := (SetDict6aA.sslots sp).
Local Abbreviation TSL := (SetDict6aC.TSL p).
Local Abbreviation KREGS := (SetDict6aC.KREGS S).
Local Abbreviation LSL := (SetDict6aC.LSL S).
Local Abbreviation SHW_SRI := (SetDict6aA.SHW_SRI mem S sp p zp ds ROM HFW HSHW HAM HLFimg HFRimg).
Local Abbreviation sd_fw :=
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.SetDict6aAfw.sd_fw mem S sp p zp ds ROM RNG HFW HF HD2 PV2 ROM_local HUB
     HSHW HAM AMEMCPY AMEMSET HUBT HINP RBUF HLFimg HFRimg).
Local Abbreviation SRI_frame :=
  (SetDict6aA.SRI_frame mem S sp p zp ds ROM HFW HD2 PV2 ROM_local HLFimg HFRimg HFRap HFRb).
Local Abbreviation sslots_agree := (SetDict6aA.sslots_agree mem S sp p zp ds HFW HFRb).
Local Abbreviation LFW_frame := (SetDict6aA.LFW_frame mem S sp p zp ds HFW HFRap).
Local Abbreviation is_loopA :=
  (SetDict6aB.is_loopA mem S sp p zp ds ROM RNG HFW HF HD2 PV2 ROM_local HUB HSHW HAM HLFimg HFRimg).
Local Abbreviation oh_entryA :=
  (SetDict6aC.oh_entryA mem S sp p zp ds ROM RNG HFW HF HD2 PV2 HROM ROM_local HUB HSHW HAM AMEMCPY AMEMSET HUBT HINP RBUF HLFimg HFRimg
     HFRap HFRb HFR H160 H168 H176).
Local Abbreviation oh_exitA :=
  (SetDict6aC.oh_exitA mem S sp p zp ds ROM RNG HFW HF HD2 PV2 HROM ROM_local HUB HSHW HAM AMEMCPY AMEMSET HUBT HINP RBUF HLFimg HFRimg
     HFRap HFRb HFR H160 H168 H176).
Local Abbreviation oh_checkA :=
  (SetDict6aC.oh_checkA mem S sp p zp ds ROM RNG HFW HF HD2 PV2 HROM ROM_local HUB HSHW HAM AMEMCPY AMEMSET HUBT HINP RBUF HLFimg HFRimg
     HFRap HFRb HFR H160 H168 H176).
Local Abbreviation frame_aparts :=
  (SetDict6aC.frame_aparts mem S sp p zp ds ROM RNG HFW HF HD2 PV2 HROM ROM_local HUB HSHW HAM AMEMCPY AMEMSET HUBT HINP RBUF HLFimg HFRimg
     HFRap HFRb HFR H160 H168 H176).
Local Abbreviation slot168 :=
  (SetDict6aC.slot168 mem S sp p zp ds ROM RNG HFW HF HD2 PV2 HROM ROM_local HUB HSHW HAM AMEMCPY AMEMSET HUBT HINP RBUF HLFimg HFRimg
     HFRap HFRb HFR H160 H168 H176).
Local Abbreviation slot176 :=
  (SetDict6aC.slot176 mem S sp p zp ds ROM RNG HFW HF HD2 PV2 HROM ROM_local HUB HSHW HAM AMEMCPY AMEMSET HUBT HINP RBUF HLFimg HFRimg
     HFRap HFRb HFR H160 H168 H176).

Local Ltac open_fw := open_fwpre HFW;
  unfold FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK in *.
Local Ltac regkeep Hfr := lazymatch goal with |- getr _ ?r = _ => rewrite (Hfr r eq_refl) end.
Local Ltac reg_goalD HR Hfr :=
  first [ regkeep Hfr; assumption
        | let Ax := fresh "Ax" in lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as Ax end;
          rewrite Ax; rewrite ?szwrap32_small by lia; first [reflexivity | f_equal; lia] ].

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
        | rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | div_lia
        | fwa_unhide; lia
        | fwa_lia ]
  end.

Local Ltac runD s fuel dirs rdv0 pins0 vb pvx :=
  let pins := eval vm_compute in pins0 in
  let rdv := eval vm_compute in rdv0 in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs sdCA fuel dirs rdv pins vb NoRegions
      (S :: sp :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) NoVals
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.

Local Ltac prepD m s HRI :=
  open_fw; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.open_ub HUB;
  let Hz := fresh "Hz" in let Hgr := fresh "Hgr" in let MS0 := fresh "MS0" in
  pose proof HRI as (Hz & _ & Hgr & _);
  pose proof (fp_mapS _ _ _ _ _ _ _ _ _ _ _ HFW) as MS0;
  assert (MS : mapped m S dsl_SIZE) by (intros x Hx; apply Hgr, MS0, Hx); clear MS0;
  assert (MF : mapped m sp 184) by (intros x Hx; apply Hgr, HFRm, Hx);
  unfold mapped, dsl_SIZE in MS, MF;
  let SH := fresh "SH" in pose proof (SHW_SRI m s HRI) as SH;
  let RTC := fresh "RTC" in let TB := fresh "TB" in let SSS := fresh "SSS" in let SSW := fresh "SSW" in
  let SSP := fresh "SSP" in let SSH := fresh "SSH" in let SSZ := fresh "SSZ" in
  destruct SH as (RTC & TB & SSS & SSW & SSP & SSH & SSZ & _); unfold dsl_SIZE, zsl_SIZE in SSS, SSZ;
  clear RTC TB SSW SSP SSH SSZ;
  let AMB := fresh "AMB" in pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB;
  let AMS := fresh "AMS" in
  pose proof HAM as (AMS & _);
  unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE, zsl_SIZE in AMS;
  let FA := fresh "FA" in pose proof frame_aparts as FA.

Local Abbreviation shE k := (EAdd (EShr (EAdd (EVar 32) (ELit k)) 3) (ELit 2147450880)) (only parsing).
Local Abbreviation SE k := (EAdd (EVar 32) (ELit k)) (only parsing).

Local Ltac side_only tac := lazymatch goal with _ : regs_ok _ _ _ |- _ => idtac | |- _ => tac end.
Local Ltac ubs_close :=
  side_only ltac:(repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end;
                  first [ lia | cbn; lia | rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia
                        | Z.div_mod_to_equations; lia ]).

Lemma first_checkA : forall regs m s,
  SRI m s -> SC s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 180) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 180) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 8) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 172) ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateSetDictionary + 0x438)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 3 <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateSetDictionary + 0x500)) : word)
                          else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateSetDictionary + 0x780)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ SRI m' s /\ sslots m' TSL
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 172)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 180) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 4
    /\ (3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.SetDict6aB.SREGS S sp R /\ KREGS R /\ sslots m' LSL).
Proof using AMEMCPY AMEMSET H160 H168 H176 HAM HD2 HF HFR HFRap HFRb HFRimg HFRm HFW HINP HLFimg HROM HSHW HUB HUBT PV2 RBUF ROM_local.
  intros regs m s HRI HK HW O2 O22 O25 O26 O19 O8 O18. prepD m s HRI. open_wf HW.
  cellS Hz dsl_lookahead C180. unfold cell in C180.
  pose proof (slot168 m s HRI) as S168. pose proof (slot176 m s HRI) as S176. unfold cell in S168, S176.
  assert (H0 : 0 <= sp) by lia. assert (H1 : sp + 184 <= 2 ^ 64) by lia.
  fwa_hide.
  destruct (Z.leb_spec 3 (ds_lookahead s)) as [L3|L3].
  - runD s 90%nat [false; false] [RVal (ELit 0); RVal (EVar 41); RVal (EVar 32); RVal (SE 172)]
      [(2, EVar 33); (22, ELit 2147450880); (25, SE 180); (26, shE 180);
       (19, EAdd (EShr (EVar 37) 3) (ELit 2147450880)); (8, EAdd (EVar 37) (ELit 8)); (18, SE 172)]
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 65537)]
      [ds_lookahead s].
    6: fo_acc_pre.
    22: try symexF_acc. 21: try symexF_acc. 20: try symexF_acc. 19: try symexF_acc.
    18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc.
    14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc.
    10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc.
    6: try symexF_acc.
    5: fo_sok_pre.
    19: fo_sok_one. 18: fo_sok_one. 17: fo_sok_one. 16: fo_sok_one.
    15: fo_sok_one. 14: fo_sok_one. 13: fo_sok_one. 12: fo_sok_one.
    11: fo_sok_one. 10: fo_sok_one. 9: fo_sok_one. 8: fo_sok_one.
    7: fo_sok_one. 6: fo_sok_one. 5: fo_sok_one.
    4: fo_fb. 3: fo_vb. 2: fo_pins.
    1: fo_sc_pre.
    7: symex_cbn; symex_auto. 6: symex_cbn; symex_auto. 5: symex_cbn; symex_auto. 4: symex_cbn; symex_auto.
    3: symex_cbn; symex_auto. 2: symex_cbn; symex_auto. 1: symex_cbn; symex_auto.
    all: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [sc_close] end. all: try solve [ubs_close].
    fwa_unhide.
    lazymatch goal with HR : regs_ok _ _ ?R, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      exists R, M; split; [exact Hms|];
      split; [repeat (eapply SRI_frame; [| exact HK | rewrite length_Z_to_le_bytes; lia]); exact HRI|];
      split; [unfold SetDict6aC.TSL; cbn [SetDict6aA.sslots]; repeat split; frame_towerD H0 H1|];
      split; [reg_goalD HR Hfr|]; split; [reg_goalD HR Hfr|]; split; [reg_goalD HR Hfr|];
      split; [reg_goalD HR Hfr|]; split; [reg_goalD HR Hfr|];
      split; [exact (Hfr 3%bv eq_refl)|]; split; [exact (Hfr 4%bv eq_refl)|];
      intros _; split;
      [ unfold SREGS; repeat match goal with |- _ /\ _ => split end; reg_goalD HR Hfr
      | split;
        [ unfold SetDict6aC.KREGS; repeat match goal with |- _ /\ _ => split end; reg_goalD HR Hfr
        | unfold SetDict6aC.LSL; cbn [SetDict6aA.sslots]; repeat split; frame_towerD H0 H1 ] ]
    end.
  - runD s 30%nat [false; true] [RVal (ELit 0); RVal (EVar 41)]
      [(2, EVar 33); (22, ELit 2147450880); (25, SE 180); (26, shE 180);
       (19, EAdd (EShr (EVar 37) 3) (ELit 2147450880)); (8, EAdd (EVar 37) (ELit 8)); (18, SE 172)]
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 65537)]
      [ds_lookahead s].
    6: fo_acc_pre.
    10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc.
    6: try symexF_acc.
    5: fo_sok_pre.
    11: fo_sok_one. 10: fo_sok_one. 9: fo_sok_one. 8: fo_sok_one.
    7: fo_sok_one. 6: fo_sok_one. 5: fo_sok_one.
    4: fo_fb. 3: fo_vb. 2: fo_pins.
    1: fo_sc_pre.
    5: symex_cbn; symex_auto. 4: symex_cbn; symex_auto. 3: symex_cbn; symex_auto. 2: symex_cbn; symex_auto.
    1: symex_cbn; symex_auto.
    all: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [sc_close] end. all: try solve [ubs_close].
    fwa_unhide.
    lazymatch goal with HR : regs_ok _ _ ?R, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      exists R, M; split; [exact Hms|];
      split; [repeat (eapply SRI_frame; [| exact HK | rewrite length_Z_to_le_bytes; lia]); exact HRI|];
      split; [unfold SetDict6aC.TSL; cbn [SetDict6aA.sslots]; repeat split; frame_towerD H0 H1|];
      split; [reg_goalD HR Hfr|]; split; [reg_goalD HR Hfr|]; split; [reg_goalD HR Hfr|];
      split; [reg_goalD HR Hfr|]; split; [reg_goalD HR Hfr|];
      split; [exact (Hfr 3%bv eq_refl)|]; split; [exact (Hfr 4%bv eq_refl)|];
      intros; lia
    end.
Qed.

Lemma ol_loopA : forall f regs m s,
  SRI m s -> SC s -> OI s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.SetDict6aB.SREGS S sp regs -> KREGS regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s) ->
  sslots m TSL -> sslots m LSL -> 3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) < Z.of_nat f ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateSetDictionary + 0x500)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateSetDictionary + 0x788)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ SRI m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.setdict_outer f s) /\ SC (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.setdict_outer f s) /\ OI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.setdict_outer f s)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.setdict_outer f s) < 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.setdict_outer f s))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.SetDict6aB.SREGS S sp R /\ KREGS R /\ sslots m' TSL
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 4.
Proof using AMEMCPY AMEMSET H160 H168 H176 HAM HD2 HF HFR HFRap HFRb HFRimg HFW HINP HLFimg HROM HSHW HUB HUBT PV2 RBUF ROM_local.
  induction f as [|f IH]; intros regs m s HRI HK HOI HSR HKR H15 HTS HLS H3 Hf.
  { destruct HOI as (HW & _). pose proof (wf_ai _ _ _ HW). lia. }
  pose proof HOI as (HW & Hih & Hbs & Hq & Hhw).
  pose proof (wf_ai _ _ _ HW) as Vai. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_ins _ _ _ HW) as Vins.
  pose proof (wf_wsr _ _ _ HW) as Vwsr.
  destruct (oh_entryA regs m s HRI HK HOI HSR HKR H15 HLS H3) as (R1 & Hms1 & HSR1 & HIR1 & HIV1 & Hfr1).
  assert (HKR1 : KREGS R1) by (eapply SetDict6aC.KREGS_via; [exact HKR | exact Hfr1 | reflexivity]).
  set (str := ds_strstart s) in *. set (n := ds_lookahead s - 2) in *.
  destruct (is_loopA (Z.to_nat n) R1 m s str n ltac:(lia) ltac:(lia) HRI HK HSR1 HIR1 HIV1)
    as (R2 & m2 & Hms2 & HRI2 & HK2 & Hstr2 & HSR2 & HIR2 & HIV2 & Hfr2 & Hag2).
  assert (HKR2 : KREGS R2) by (eapply SetDict6aC.KREGS_via; [exact HKR1 | exact Hfr2 | reflexivity]).
  cbn [setdict_outer]. replace (MIN_MATCH <=? ds_lookahead s) with true by (symmetry; apply Z.leb_le; exact H3).
  cbv zeta. change (MIN_MATCH - 1) with 2. fold str. fold n.
  destruct (setdict_inner (Z.to_nat n) s str n) as [s1 str1] eqn:E. cbn [fst snd] in *. subst str1.
  pose proof (z3_inner (Z.to_nat n) s str n) as Z3. rewrite E in Z3. cbn [fst] in Z3.
  destruct (z3_fields s s1 Z3) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
  pose proof HIR2 as (B15 & B13 & B12 & B14 & B16 & B17).
  destruct HIV2 as (Vsh & Vhm & Vwm & Vstr & Vsl2 & Vih2 & Hwb2 & Hpb2 & Hhb2).
  pose proof HK2 as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  destruct (oh_exitA R2 m2 s1 (str + n) HRI2 HK2 HSR2 HKR2 B13 ltac:(lia))
    as (R3 & m3 & Hms3 & HRI3 & A1 & A10 & A18 & Hfr3 & Hag3).
  set (s2 := set_lookahead (set_strstart s1 (str + n)) 2) in *.
  assert (HK3 : SC s2) by (subst s2; unfold SetDict6aA.SC, FillWin6aA.CSTL in HK2 |- *; dsred; tauto).
  assert (HW3 : fw_wf ws hs s2).
  { subst s2 str n. apply fw_wf_after_inner; try assumption; lia. }
  assert (HB3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.BSI s2) by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.BSI; subst s2; dsred; lia).
  assert (Q2 : getr R3 2 = zw sp) by (rewrite (Hfr3 2%bv eq_refl); exact (proj1 HSR2)).
  destruct (sd_fw R3 m3 s2 ((waddr! (AddrAU.f_deflateSetDictionary + 0x6f8)) : word) HRI3 HK3 HW3
              ltac:(subst s2; dsred; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia) HB3
              ltac:(apply ret_ok_even; reflexivity) A1 Q2 A10)
    as (R4 & m4 & Hms4 & A2 & Hfr4 & HRI4 & HK4 & HW4 & HB4 & HagF).
  set (s3 := fill_window s2) in *.
  destruct (fw_props s2 ltac:(rewrite (wf_ws _ _ _ HW3); lia) ltac:(exact (proj1 (wf_ins _ _ _ HW3)))
              ltac:(rewrite (wf_hmask _ _ _ HW3); pose proof (wf_hsr _ _ _ HW3); lia))
    as (C1 & C2 & _ & C4).
  fold s3 in C1, C2, C4.
  assert (C3 : 0 <= ds_ins_h s3 < 2 ^ 16) by (apply C4; exact Vih2).
  assert (HSR4 : SREGS S sp R4).
  { eapply SREGS_via; [| exact Hfr4 | reflexivity]. eapply SREGS_via; [exact HSR2 | exact Hfr3 | reflexivity]. }
  pose proof HKR2 as (K1 & K9 & K18 & K30).
  assert (Q9 : getr R4 9 = zw ((S + 172) / 2 ^ 3 + 2147450880))
    by (rewrite (Hfr4 9%bv eq_refl), (Hfr3 9%bv eq_refl); exact K9).
  assert (Q18 : getr R4 18 = zw ((S + 180) / 2 ^ 3 + 2147450880))
    by (rewrite (Hfr4 18%bv eq_refl); exact A18).
  assert (D2 : disj_franges [(S + 128, 4); (PV, 2 * ws); (HD, 2 * hs)] sp 184)
    by (intros x Hx HL; apply (HFRap x Hx); unfold SetDict6aA.RGS, dsl_SIZE; cbn in HL |- *; lia).
  assert (D3 : disj_franges [(S + 172, 4); (S + 180, 4)] sp 184)
    by (intros x Hx HL; apply (HFRap x Hx); unfold SetDict6aA.RGS, dsl_SIZE; cbn in HL |- *; lia).
  assert (HTS4 : sslots m4 TSL).
  { eapply sslots_agree; [| reflexivity | exact HagF | exact LFW_frame].
    eapply sslots_agree; [| reflexivity | exact Hag3 | exact D3].
    eapply sslots_agree; [exact HTS | reflexivity | exact Hag2 | exact D2]. }
  assert (HLS4 : sslots m4 LSL).
  { eapply sslots_agree; [| reflexivity | exact HagF | exact LFW_frame].
    eapply sslots_agree; [| reflexivity | exact Hag3 | exact D3].
    eapply sslots_agree; [exact HLS | reflexivity | exact Hag2 | exact D2]. }
  destruct (oh_checkA R4 m4 s3 HRI4 HK4 HW4 HSR4 Q9 Q18 HLS4) as (R5 & Hms5 & A15 & A105 & HKR5 & Hfr5).
  assert (Ls2 : ds_lookahead s2 = 2) by reflexivity.
  assert (Ss2 : ds_strstart s2 = str + n) by reflexivity.
  assert (Bs2 : ds_block_start s2 = ds_block_start s) by exact E15.
  assert (As2 : cs_avail_in (ds_strm s2) = cs_avail_in (ds_strm s)) by exact (f_equal cs_avail_in E13).
  rewrite Ls2, As2 in C1. rewrite Ss2, Bs2 in C2.
  assert (Hhw3 : 0 <= ds_high_water s3 <= 2 * ws).
  { assert (Hh2 : ds_high_water s2 = ds_high_water s) by exact E12.
    assert (Hw2 : ds_window_size s2 = ds_window_size s) by exact E3.
    pose proof (wf_wsz _ _ _ HW) as Vw. pose proof (wf_wsz _ _ _ HW4) as Vw4.
    pose proof (hw_fw ws hs s2 HW4 ltac:(rewrite Hh2, Hw2, Vw; lia)) as H. fold s3 in H. rewrite Vw4 in H. exact H. }
  assert (HOI3 : OI s3).
  { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SetDict6uC.OI. split; [exact HW4|]. split; [exact C3|]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.BSI in HB4. split; [lia|].
    split; [subst str n; lia | exact Hhw3]. }
  assert (Hms : mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_deflateSetDictionary + 0x500)) : word) m s6a_rom)
                  (mkst R5 (if 3 <=? ds_lookahead s3 then ((waddr! (AddrAU.f_deflateSetDictionary + 0x500)) : word)
                            else ((waddr! (AddrAU.f_deflateSetDictionary + 0x788)) : word)) m4 s6a_rom)).
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
    eapply mstepsF_trans; [exact Hms3|]. eapply mstepsF_trans; [exact Hms4 | exact Hms5]. }
  assert (HSR5 : SREGS S sp R5) by (eapply SREGS_via; [exact HSR4 | exact Hfr5 | reflexivity]).
  assert (G35 : getr R5 3 = getr regs 3)
    by (rewrite (Hfr5 3%bv eq_refl), (Hfr4 3%bv eq_refl), (Hfr3 3%bv eq_refl), (Hfr2 3%bv eq_refl);
        exact (Hfr1 3%bv eq_refl)).
  assert (G45 : getr R5 4 = getr regs 4)
    by (rewrite (Hfr5 4%bv eq_refl), (Hfr4 4%bv eq_refl), (Hfr3 4%bv eq_refl), (Hfr2 4%bv eq_refl);
        exact (Hfr1 4%bv eq_refl)).
  destruct (Z.leb_spec 3 (ds_lookahead s3)) as [L3|L3].
  -
    assert (Hf3 : cs_avail_in (ds_strm s3) < Z.of_nat f) by (rewrite Nat2Z.inj_succ in Hf; lia).
    destruct (IH R5 m4 s3 HRI4 HK4 HOI3 HSR5 HKR5 A15 HTS4 HLS4 L3 Hf3)
      as (R6 & m6 & Hms6 & HRI6 & HK6 & HOI6 & L6 & A6 & A106 & HSR6 & HKR6 & HTS6 & G36 & G46).
    exists R6, m6. split; [eapply mstepsF_trans; [exact Hms | exact Hms6]|].
    split; [exact HRI6|]. split; [exact HK6|]. split; [exact HOI6|]. split; [exact L6|]. split; [exact A6|].
    split; [exact A106|]. split; [exact HSR6|]. split; [exact HKR6|]. split; [exact HTS6|].
    split; [rewrite G36; exact G35 | rewrite G46; exact G45].
  -
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SetDict6uC.sdo_stay f s3) by (unfold MIN_MATCH; lia).
    exists R5, m4. split; [exact Hms|]. split; [exact HRI4|]. split; [exact HK4|]. split; [exact HOI3|].
    split; [lia|]. split; [exact A15|]. split; [exact A105|]. split; [exact HSR5|]. split; [exact HKR5|].
    split; [exact HTS4|].
    split; [exact G35 | exact G45].
Qed.

Local Abbreviation Y0 := (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds)).

Theorem sd_loopsA : forall regs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateSetDictionary + 0x438)) : word) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 180) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 180) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 8) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 172) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead ds = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.BSI ds -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart ds - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start ds + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds) <= 2 ^ 62 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water ds <= 2 * ws ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window) : word) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 3 <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window ds)
                          then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateSetDictionary + 0x788)) : word)
                          else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateSetDictionary + 0x780)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ SRI m' Y0 /\ SC Y0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs Y0 /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water Y0 <= 2 * ws /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead Y0 < 3
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 172)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 180) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead Y0)
    /\ (3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window ds) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S)
    /\ sslots m' TSL
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 4.
Proof using HFW HF HD2 PV2 HROM ROM_local HUB HSHW HAM AMEMCPY AMEMSET HUBT HINP RBUF HLFimg HFRimg HFRap HFRb HFR
            H160 H168 H176 HFRm.
  intros regs O1 O2 O10 O22 O25 O26 O19 O8 O18 L0 HB0 Hq0 Hhw0.
  pose proof (SetDict6aA.SRI_init mem S sp p zp ds ROM HFW HROM) as HRI0.
  pose proof (SetDict6aA.SC_init mem S sp p zp ds HFW) as HK0.
  pose proof (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW) as HW0.
  pose proof (wf_ai _ _ _ HW0) as Vai.
  destruct (sd_fw regs mem ds ((waddr! (AddrAU.f_deflateSetDictionary + 0x438)) : word) HRI0 HK0 HW0
              ltac:(rewrite L0; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia) HB0
              ltac:(apply ret_ok_even; reflexivity) O1 O2 O10)
    as (R1 & m1 & Hms1 & A2 & Hfr1 & HRI1 & HK1 & HW1 & HB1 & HagF1).
  set (s1 := fill_window ds) in *.
  destruct (first_checkA R1 m1 s1 HRI1 HK1 HW1 A2
              ltac:(rewrite (Hfr1 22%bv eq_refl); exact O22) ltac:(rewrite (Hfr1 25%bv eq_refl); exact O25)
              ltac:(rewrite (Hfr1 26%bv eq_refl); exact O26) ltac:(rewrite (Hfr1 19%bv eq_refl); exact O19)
              ltac:(rewrite (Hfr1 8%bv eq_refl); exact O8) ltac:(rewrite (Hfr1 18%bv eq_refl); exact O18))
    as (R2 & m2 & Hms2 & HRI2 & HTS2 & B2 & B22 & B18 & B30 & B15 & G32 & G42 & HLP).
  rewrite (Hfr1 3%bv eq_refl) in G32. rewrite (Hfr1 4%bv eq_refl) in G42.
  destruct (fw_props ds ltac:(pose proof (wf_wsr _ _ _ HW0); lia)
              ltac:(exact (proj1 (wf_ins _ _ _ HW0)))
              ltac:(pose proof (wf_hmask _ _ _ HW0); pose proof (wf_hsr _ _ _ HW0); lia))
    as (C1 & C2 & C3 & _).
  fold s1 in C1, C2, C3.
  assert (Hhw1 : 0 <= ds_high_water s1 <= 2 * ws).
  { pose proof (wf_wsz _ _ _ HW0) as Vw. pose proof (wf_wsz _ _ _ HW1) as Vw1.
    pose proof (hw_fw ws hs ds HW1 ltac:(rewrite Vw; lia)) as H. fold s1 in H. rewrite Vw1 in H. exact H. }
  assert (Hms : mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAU.f_fill_window) : word) mem s6a_rom)
                  (mkst R2 (if 3 <=? ds_lookahead s1 then ((waddr! (AddrAU.f_deflateSetDictionary + 0x500)) : word)
                            else ((waddr! (AddrAU.f_deflateSetDictionary + 0x780)) : word)) m2 s6a_rom)).
  { eapply mstepsF_trans; [exact Hms1 | exact Hms2]. }
  destruct (Z.leb_spec 3 (ds_lookahead s1)) as [L3|L3].
  - destruct (HLP L3) as (HSR2 & HKR2 & HLS2).
    assert (HOI1 : OI s1).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SetDict6uC.OI. split; [exact HW1|].
      split; [destruct (C3 ltac:(left; rewrite L0; unfold MIN_MATCH; lia)) as [C|C]; [unfold MIN_MATCH in C; lia | exact C]|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.BSI in HB1. split; [lia|]. split; [lia | exact Hhw1]. }
    destruct (ol_loopA (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) R2 m2 s1 HRI2 HK1 HOI1 HSR2 HKR2 B15 HTS2 HLS2 L3
                ltac:(rewrite Z2Nat.id by lia; lia))
      as (R3 & m3 & Hms3 & HRI3 & HK3 & HOI3 & L33 & A3 & A103 & HSR3 & HKR3 & HTS3 & G33 & G43).
    pose proof HSR3 as (Q2 & Q22 & _). pose proof HKR3 as (K1 & K9 & K18 & K30).
    exists R3, m3. split; [eapply mstepsF_trans; [exact Hms | exact Hms3]|].
    split; [exact HRI3|]. split; [exact HK3|]. split; [exact (proj1 HOI3)|].
    split; [exact (proj2 (proj2 (proj2 (proj2 HOI3))))|]. split; [exact L33|].
    split; [exact Q2|]. split; [exact Q22|]. split; [exact K18|]. split; [exact K30|]. split; [exact A3|].
    split; [intros _; split; [exact A103 | exact K1]|]. split; [exact HTS3|].
    split; [rewrite G33; exact G32 | rewrite G43; exact G42].
  - rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SetDict6uC.sdo_stay _ s1) by (unfold MIN_MATCH; lia).
    exists R2, m2. split; [exact Hms|]. split; [exact HRI2|]. split; [exact HK1|]. split; [exact HW1|].
    split; [exact Hhw1|]. split; [lia|]. split; [exact B2|]. split; [exact B22|]. split; [exact B18|].
    split; [exact B30|]. split; [exact B15|]. split; [intros; lia|]. split; [exact HTS2|].
    split; [exact G32 | exact G42].
Qed.

End SDD.
End FXG.
