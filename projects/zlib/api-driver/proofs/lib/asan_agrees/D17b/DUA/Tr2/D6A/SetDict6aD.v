(*             (                     ;     speed edition, SUPERSEDES         ): proof only, every sentence under the
       gate (same-load variant round sddv1): each runD in the     OPEN-ASSERT split (symexF_open and ob_sc .. ob_acc word
   for word from the placed DStA6a_B, runD_open = runD with symexF_open, runD_tail = runD's own tail on every goal it
   covered) *)
(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*              (ASan deflate, deflateSetDictionary part 2): part D, setdict's body on the dsl ASan image from the
   first fill_window call's entry to the exits into the tail, composed: the first fill (SetDict6aA.sd_fw), the check
   after it with the frame spills (first_checkA, + 0x3a8 .. + 0x498 or + 0x694), and the outer loop (ol_loopA, + 0x498
   .. + 0x698: SetDict6aC's pieces around SetDict6aB.is_loopA and the second fill), against
   Deflate.setdict_outer (Z.to_nat (avail_in + 2)) (fill_window ds). The twin of        's                        /
   sd_loops in the footprint form; the frame's spills are tracked as cells (SetDict6aA.sslots). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FillWinF6aG. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require SetDict6aA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require SetDict6aC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import SetDict6aB.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   (*              #[local], GLOBAL REDEFINITIONS class A *)
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Local Ltac sd_frame_acc :=
  lazymatch goal with
  | |- acc_in _ (zw ?E, _) => match goal with H : rng _ ?b 200 |- _ => lazymatch E with context [b] => fwf_acc_by H end end
  end.
Local Ltac symexF_acc_hook0 ::= first [ sd_frame_acc | fwf_hook ].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** a frame slot through the store to slot 0 (symex writes its address as sp) *)
Lemma cell_wo_spp0 : forall (m : word -> option byte) (sp c : Z) v bs,
  cell s6a_segs m (sp + c) 8 v -> 0 <= sp -> sp + 200 <= 2 ^ 64 -> length bs = 8%nat ->
  (8 <=? c) && (c + 8 <=? 200) = true ->
  cell s6a_segs (wbytes m (zw sp) bs) (sp + c) 8 v.
Proof.
  intros m sp c v bs Hc Hsp0 Hsp Hl Hb. rewrite !Bool.andb_true_iff, !Z.leb_le in Hb.
  apply cell_write_other; [exact Hc | lia | cbn; lia | lia | rewrite Hl; cbn; lia | rewrite Hl; cbn; lia].
Qed.

End FXG.

(* SetDict6aA.frame_towerP with the store to slot 0 *)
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

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section SDD.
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
(* zlib 1.4: the spill area is [sp, sp + 200) (ra .. s11 at sp + 296 .. 200), the frame 304, strm's slot 192 *)
Hypothesis HFRimg : forall x, sp <= x < sp + 200 -> IMG6A_LO <= x < IMG6A_HI -> False.
Hypothesis HFRap : disj_franges (SetDict6aA.RGS S p zp ds) sp 200.
Hypothesis HFRb : sp + 304 <= 2 ^ 47.
Hypothesis HFR : rng RNG sp 200.
Hypothesis H192 : cell s6a_segs mem (sp + 192) 8 strm.
(** the frame's spill slots are mapped (the stores need it) *)
Hypothesis HFRm : mapped mem sp 200.

Local Abbreviation SRI := (SetDict6aA.SRI mem S sp p zp ds ROM).
Local Abbreviation SC := (SetDict6aA.SC ds).
Local Abbreviation OI := (SetDict6uC.OI ds).
Local Abbreviation IINV := (SetDict6uB.IINV ds).
Local Abbreviation IREGSA := (SetDict6aB.IREGSA p).
Local Abbreviation sslots := (SetDict6aA.sslots sp).
Local Abbreviation TSL := (SetDict6aC.TSL S).
Local Abbreviation LSL := (SetDict6aC.LSL S).
Local Abbreviation SHW_SRI := (SetDict6aA.SHW_SRI mem S sp p zp ds ROM HFW HSHW HAM HLFimg HFRimg).
Local Abbreviation sd_fw :=
  (SetDict6aA.sd_fw mem S sp p zp ds ROM RNG HFW HF Hwrap0 HD2 PV2 ROM_local HUB HSHW HAM AMEMCPY AMEMSET ADLERF CRCF
                    HINP HLFimg HFRimg).
Local Abbreviation SRI_frame :=
  (SetDict6aA.SRI_frame mem S sp p zp ds ROM HFW HD2 PV2 ROM_local HLFimg HFRimg HFRap HFRb).
Local Abbreviation sslots_agree := (SetDict6aA.sslots_agree mem S sp p zp ds HFW HFRb).
Local Abbreviation LFW_frame := (SetDict6aA.LFW_frame mem S sp p zp ds HFW HFRap).
Local Abbreviation is_loopA :=
  (SetDict6aB.is_loopA mem S sp p zp ds ROM RNG HFW HF HD2 PV2 ROM_local HUB HSHW HAM HLFimg HFRimg).
Local Abbreviation oh_entryA :=
  (SetDict6aC.oh_entryA mem S sp p zp ds ROM RNG HFW HF HD2 PV2 HUB HSHW HAM HINP HLFimg HFRimg HFRap HFRb HFR).
Local Abbreviation oh_exitA :=
  (SetDict6aC.oh_exitA mem S sp p zp ds ROM RNG HFW HF HD2 PV2 ROM_local HUB HSHW HAM HINP HLFimg HFRimg HFRap HFRb).
Local Abbreviation oh_checkA :=
  (SetDict6aC.oh_checkA mem S sp p zp ds ROM RNG HFW HF HD2 PV2 HUB HSHW HAM HINP HLFimg HFRimg HFRap HFRb HFR H192).
Local Abbreviation frame_aparts := (SetDict6aC.frame_aparts mem S sp p zp ds HFW HFRap).

Local Ltac open_fw := open_fwpre HFW; unfold FW_STK in *.
Local Ltac regkeep Hfr := lazymatch goal with |- getr _ ?r = _ => rewrite (Hfr r eq_refl) end.
(* a register goal at a run's end: kept, or the run's value *)
Local Ltac reg_goalD HR Hfr :=
  first [ regkeep Hfr; assumption
        | let Ax := fresh "Ax" in lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as Ax end;
          rewrite Ax; rewrite ?szwrap32_small by lia; first [reflexivity | f_equal; lia] ].

(*             (    speed edition): keep only the Z-arithmetic facts before a whole-context lia / div_mod_to_equations
   (           's speedfix_d6a form,                ); the 11-15 tactics stay the fallback of each first [..] *)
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

(*             (    speed, ENGINE rows: the OPEN-ASSERT split of                      ): symexF_open and ob_sc .. ob_acc
   word for word from the placed                             (             's r2 port of E1.SymEx2F's symexF);
   runD_open = runD with symexF_open; runD_tail = runD's own tail *)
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
Local Ltac runD_tail := lazymatch goal with |- acc_in _ _ => idtac | _ => fwf_clear end.
Local Ltac runD_open s fuel dirs rdv0 pins0 vb pvx :=
  let pins := eval vm_compute in pins0 in
  let rdv := eval vm_compute in rdv0 in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs sdCA fuel dirs rdv pins vb NoRegions
      (S :: sp :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) NoVals
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.

Local Ltac runD s fuel dirs rdv0 pins0 vb pvx :=
  let pins := eval vm_compute in pins0 in
  let rdv := eval vm_compute in rdv0 in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF s6a_segs sdCA fuel dirs rdv pins vb NoRegions
      (S :: sp :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) NoVals
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | _ => fwf_clear end
  end.

Local Ltac prepD m s HRI :=
  open_fw; FillWin6uA.open_ub HUB;
  let Hz := fresh "Hz" in let Hgr := fresh "Hgr" in let MS0 := fresh "MS0" in
  pose proof HRI as (Hz & _ & Hgr & _);
  pose proof (fp_mapS _ _ _ _ _ _ _ _ _ _ _ HFW) as MS0;
  assert (MS : mapped m S dsl_SIZE) by (intros x Hx; apply Hgr, MS0, Hx); clear MS0;
  assert (MF : mapped m sp 200) by (intros x Hx; apply Hgr, HFRm, Hx);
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
  (*             (   ): the four frame disjunctions as separate facts, so fwa_hide hides them during the runs *)
  let FA1 := fresh "FA" in let FA2 := fresh "FA" in let FA3 := fresh "FA" in let FA4 := fresh "FA" in
  pose proof frame_aparts as (FA1 & FA2 & FA3 & FA4).

Local Abbreviation shE k := (EAdd (EShr (EAdd (EVar 32) (ELit k)) 3) (ELit 2147450880)) (only parsing).
Local Abbreviation SE k := (EAdd (EVar 32) (ELit k)) (only parsing).

(** + 0x2d0 (back from the first fill_window; zlib 1.4): lookahead's shadow check, the spills S + 5932, shadow(S + 48),
    the saved wrap, S + 48 and &lookahead (slots 88 .. 112, 184); lookahead < 3 goes to the tail (+ 0x5bc), else the
    fields' addresses and their shadow addresses into the registers and the slots 8 .. 40, 120 .. 176, s10 = 2, on to
    the loop's head (+ 0x3c0). 1.3.1: the spills pv + 8 .. (slots 72 .. 96, 168), slots 0 .. 32, 104 .. 160 *)
Lemma first_checkA : forall regs m s (wv : Z),
  SRI m s -> SC s -> fw_wf ws hs s ->
  getr regs 2 = zw sp -> getr regs 8 = zw 2147450880 -> getr regs 9 = zw S -> getr regs 18 = zw (S + 180) ->
  getr regs 23 = zw (S + 5932) -> getr regs 25 = zw (S + 48) -> getr regs 26 = zw wv ->
  getr regs 27 = zw ((S + 48) / 2 ^ 3 + 2147450880) -> 0 <= wv < 2 ^ 64 ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflateSetDictionary + 0x2d0)) : word) m s6a_rom)
                 (mkst R (if 3 <=? ds_lookahead s then ((waddr! (AddrA.f_deflateSetDictionary + 0x3c0)) : word)
                          else ((waddr! (AddrA.f_deflateSetDictionary + 0x5bc)) : word)) m' s6a_rom)
    /\ SRI m' s /\ sslots m' (TSL wv)
    /\ getr R 2 = zw sp /\ getr R 8 = zw 2147450880 /\ getr R 9 = zw S
    /\ getr R 24 = zw ((S + 180) / 2 ^ 3 + 2147450880) /\ getr R 12 = zw (ds_lookahead s)
    /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4
    /\ (3 <= ds_lookahead s -> SREGS S sp R /\ sslots m' LSL).
Proof.
  intros regs m s wv HRI HK HW O2 O8 O9 O18 O23 O25 O26 O27 Hwv. prepD m s HRI. open_wf HW.
  cellS Hz dsl_lookahead C180. unfold cell in C180.
  assert (H0 : 0 <= sp) by lia. assert (H1 : sp + 200 <= 2 ^ 64) by lia.
  fwa_hide.
  destruct (Z.leb_spec 3 (ds_lookahead s)) as [L3|L3].
  - runD_open s 90%nat [false; false] [RVal (ELit 0); RVal (EVar 42)]
      [(2, EVar 33); (8, ELit 2147450880); (9, EVar 32); (18, SE 180); (23, SE 5932); (25, SE 48);
       (26, EVar 41); (27, shE 48)]
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 2 ^ 64); (42%nat, 65537)]
      [wv; ds_lookahead s].
    6: (ob_acc; runD_tail). 5: (ob_rg; runD_tail). 4: (ob_fb; runD_tail). 3: (ob_vb; runD_tail).
    2: (ob_pins; runD_tail). 1: (ob_sc; runD_tail).
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => runD_tail end).
    (*             (   ): one sentence per side goal (6), in the original order; the main goal is not swept *)
    1: try solve [sc_close].
    1: try solve [sc_close].
    1: try solve [sc_close].
    1: try solve [sc_close].
    1: try solve [sc_close].
    1: try solve [sc_close].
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
      | unfold SetDict6aC.LSL; cbn [SetDict6aA.sslots]; repeat split; frame_towerD H0 H1 ]
    end.
  - runD_open s 30%nat [false; true] [RVal (ELit 0); RVal (EVar 42)]
      [(2, EVar 33); (8, ELit 2147450880); (9, EVar 32); (18, SE 180); (23, SE 5932); (25, SE 48);
       (26, EVar 41); (27, shE 48)]
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 2 ^ 64); (42%nat, 65537)]
      [wv; ds_lookahead s].
    6: (ob_acc; runD_tail). 5: (ob_rg; runD_tail). 4: (ob_fb; runD_tail). 3: (ob_vb; runD_tail).
    2: (ob_pins; runD_tail). 1: (ob_sc; runD_tail).
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => runD_tail end).
    (*             (   ): one sentence per side goal (6), in the original order; the main goal is not swept *)
    1: try solve [sc_close].
    1: try solve [sc_close].
    1: try solve [sc_close].
    1: try solve [sc_close].
    1: try solve [sc_close].
    1: try solve [sc_close].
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

(** the outer loop from + 0x498, fuel above avail_in (SetDict6uC.ol_loop's) *)
Lemma ol_loopA : forall f regs m s (wv : Z),
  SRI m s -> SC s -> OI s -> SREGS S sp regs -> getr regs 12 = zw (ds_lookahead s) ->
  sslots m (TSL wv) -> sslots m LSL -> 3 <= ds_lookahead s -> cs_avail_in (ds_strm s) < Z.of_nat f ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflateSetDictionary + 0x3c0)) : word) m s6a_rom)
                 (mkst R ((waddr! (AddrA.f_deflateSetDictionary + 0x5c0)) : word) m' s6a_rom)
    /\ SRI m' (setdict_outer f s) /\ SC (setdict_outer f s) /\ OI (setdict_outer f s)
    /\ ds_lookahead (setdict_outer f s) < 3 /\ getr R 12 = zw (ds_lookahead (setdict_outer f s))
    /\ getr R 10 = zw strm /\ SREGS S sp R /\ sslots m' (TSL wv)
    /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4.
Proof.
  induction f as [|f IH]; intros regs m s wv HRI HK HOI HSR H12 HTS HLS H3 Hf.
  { destruct HOI as (HW & _). pose proof (wf_ai _ _ _ HW). lia. }
  pose proof HOI as (HW & Hih & Hbs & Hq & Hhw).
  pose proof (wf_ai _ _ _ HW) as Vai. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_ins _ _ _ HW) as Vins.
  pose proof (wf_wsr _ _ _ HW) as Vwsr.
  (* + 0x498 .. + 0x51c *)
  destruct (oh_entryA regs m s HRI HK HOI HSR H12 HLS H3) as (R1 & Hms1 & HSR1 & HIR1 & HIV1 & Hfr1).
  (* the insert loop *)
  set (str := ds_strstart s) in *. set (n := ds_lookahead s - 2) in *.
  destruct (is_loopA (Z.to_nat n) R1 m s str n ltac:(lia) ltac:(lia) HRI HK HSR1 HIR1 HIV1)
    as (R2 & m2 & Hms2 & HRI2 & HK2 & Hstr2 & HSR2 & HIR2 & HIV2 & Hfr2 & Hag2).
  cbn [setdict_outer]. replace (MIN_MATCH <=? ds_lookahead s) with true by (symmetry; apply Z.leb_le; exact H3).
  cbv zeta. change (MIN_MATCH - 1) with 2. fold str. fold n.
  destruct (setdict_inner (Z.to_nat n) s str n) as [s1 str1] eqn:E. cbn [fst snd] in *. subst str1.
  pose proof (z3_inner (Z.to_nat n) s str n) as Z3. rewrite E in Z3. cbn [fst] in Z3.
  destruct (z3_fields s s1 Z3) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
  pose proof HIR2 as (B12 & B13 & B14 & B15 & B16 & B17 & B5 & B6 & B7).
  destruct HIV2 as (Vsh & Vhm & Vwm & Vstr & Vsl2 & Vih2 & Hwb2 & Hpb2 & Hhb2).
  pose proof HK2 as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  (* + 0x5a8 .. fill_window *)
  destruct (oh_exitA R2 m2 s1 (str + n) HRI2 HK2 HSR2 B13 ltac:(lia))
    as (R3 & m3 & Hms3 & HRI3 & A1 & A10 & Hfr3 & Hag3).
  set (s2 := set_lookahead (set_strstart s1 (str + n)) 2) in *.
  assert (HK3 : SC s2) by (subst s2; unfold SetDict6aA.SC, FillWin6aA.CSTL in HK2 |- *; dsred; clear - HK2; tauto).
  assert (HW3 : fw_wf ws hs s2).
  { subst s2 str n. apply fw_wf_after_inner; try assumption; lia. }
  assert (HB3 : FillWin6uA.BSI s2) by (unfold FillWin6uA.BSI; subst s2; dsred; lia).
  (* fill_window *)
  assert (Q2 : getr R3 2 = zw sp) by (rewrite (Hfr3 2%bv eq_refl); exact (proj1 HSR2)).
  destruct (sd_fw R3 m3 s2 ((waddr! (AddrA.f_deflateSetDictionary + 0x52c)) : word) HRI3 HK3 HW3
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
  (* the frame across the passes' stores and the fill *)
  assert (D2 : disj_franges [(S + 128, 4); (PV, 2 * ws); (HD, 2 * hs)] sp 200)
    by (intros x Hx HL; apply (HFRap x Hx); unfold SetDict6aA.RGS, dsl_SIZE; cbn in HL |- *; lia).
  assert (D3 : disj_franges [(S + 172, 4); (S + 180, 4)] sp 200)
    by (intros x Hx HL; apply (HFRap x Hx); unfold SetDict6aA.RGS, dsl_SIZE; cbn in HL |- *; lia).
  assert (HTS4 : sslots m4 (TSL wv)).
  { eapply sslots_agree; [| reflexivity | exact HagF | exact LFW_frame].
    eapply sslots_agree; [| reflexivity | exact Hag3 | exact D3].
    eapply sslots_agree; [exact HTS | reflexivity | exact Hag2 | exact D2]. }
  assert (HLS4 : sslots m4 LSL).
  { eapply sslots_agree; [| reflexivity | exact HagF | exact LFW_frame].
    eapply sslots_agree; [| reflexivity | exact Hag3 | exact D3].
    eapply sslots_agree; [exact HLS | reflexivity | exact Hag2 | exact D2]. }
  (* + 0x604 *)
  destruct (oh_checkA R4 m4 s3 HRI4 HK4 HW4 HSR4 HLS4) as (R5 & Hms5 & A12 & A105 & Hfr5).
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
  { unfold SetDict6uC.OI. split; [exact HW4|]. split; [exact C3|]. unfold FillWin6uA.BSI in HB4. split; [lia|].
    split; [subst str n; lia | exact Hhw3]. }
  assert (Hms : mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflateSetDictionary + 0x3c0)) : word) m s6a_rom)
                  (mkst R5 (if 3 <=? ds_lookahead s3 then ((waddr! (AddrA.f_deflateSetDictionary + 0x3c0)) : word)
                            else ((waddr! (AddrA.f_deflateSetDictionary + 0x5c0)) : word)) m4 s6a_rom)).
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
    eapply mstepsF_trans; [exact Hms3|]. eapply mstepsF_trans; [exact Hms4 | exact Hms5]. }
  assert (HSR5 : SREGS S sp R5) by (eapply SREGS_via; [exact HSR4 | exact Hfr5 | reflexivity]).
  (* gp / tp: no run of the pass writes them *)
  assert (G35 : getr R5 3 = getr regs 3)
    by (rewrite (Hfr5 3%bv eq_refl), (Hfr4 3%bv eq_refl), (Hfr3 3%bv eq_refl), (Hfr2 3%bv eq_refl);
        exact (Hfr1 3%bv eq_refl)).
  assert (G45 : getr R5 4 = getr regs 4)
    by (rewrite (Hfr5 4%bv eq_refl), (Hfr4 4%bv eq_refl), (Hfr3 4%bv eq_refl), (Hfr2 4%bv eq_refl);
        exact (Hfr1 4%bv eq_refl)).
  destruct (Z.leb_spec 3 (ds_lookahead s3)) as [L3|L3].
  - (* loop again *)
    assert (Hf3 : cs_avail_in (ds_strm s3) < Z.of_nat f) by (rewrite Nat2Z.inj_succ in Hf; lia).
    destruct (IH R5 m4 s3 wv HRI4 HK4 HOI3 HSR5 A12 HTS4 HLS4 L3 Hf3)
      as (R6 & m6 & Hms6 & HRI6 & HK6 & HOI6 & L6 & A6 & A106 & HSR6 & HTS6 & G36 & G46).
    exists R6, m6. split; [eapply mstepsF_trans; [exact Hms | exact Hms6]|].
    split; [exact HRI6|]. split; [exact HK6|]. split; [exact HOI6|]. split; [exact L6|]. split; [exact A6|].
    split; [exact A106|]. split; [exact HSR6|]. split; [exact HTS6|].
    split; [rewrite G36; exact G35 | rewrite G46; exact G45].
  - (* done: on to the tail *)
    rewrite (SetDict6uC.sdo_stay f s3) by (unfold MIN_MATCH; lia).
    exists R5, m4. split; [exact Hms|]. split; [exact HRI4|]. split; [exact HK4|]. split; [exact HOI3|].
    split; [lia|]. split; [exact A12|]. split; [exact A105|]. split; [exact HSR5|]. split; [exact HTS4|].
    split; [exact G35 | exact G45].
Qed.

Local Abbreviation Y0 := (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds)).

(** fill_window's entry (back to + 0x2d0) .. the tail's entry: + 0x5bc when the first fill left fewer than MIN_MATCH
    bytes, else + 0x5c0 after the loops (zlib 1.4; 1.3.1 + 0x3a8, + 0x694, + 0x698) *)
Theorem sd_loopsA : forall regs (wv : Z),
  getr regs 1 = ((waddr! (AddrA.f_deflateSetDictionary + 0x2d0)) : word) -> getr regs 2 = zw sp ->
  getr regs 10 = zw S -> getr regs 8 = zw 2147450880 -> getr regs 9 = zw S -> getr regs 18 = zw (S + 180) ->
  getr regs 23 = zw (S + 5932) -> getr regs 25 = zw (S + 48) -> getr regs 26 = zw wv ->
  getr regs 27 = zw ((S + 48) / 2 ^ 3 + 2147450880) -> 0 <= wv < 2 ^ 64 ->
  ds_lookahead ds = 0 -> FillWin6uA.BSI ds -> ds_strstart ds - ds_block_start ds + cs_avail_in (ds_strm ds) <= 2 ^ 62 ->
  0 <= ds_high_water ds <= 2 * ws ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f_fill_window) : word) mem s6a_rom)
                 (mkst R (if 3 <=? ds_lookahead (fill_window ds)
                          then ((waddr! (AddrA.f_deflateSetDictionary + 0x5c0)) : word)
                          else ((waddr! (AddrA.f_deflateSetDictionary + 0x5bc)) : word)) m' s6a_rom)
    /\ SRI m' Y0 /\ SC Y0 /\ fw_wf ws hs Y0 /\ 0 <= ds_high_water Y0 <= 2 * ws /\ ds_lookahead Y0 < 3
    /\ getr R 2 = zw sp /\ getr R 8 = zw 2147450880 /\ getr R 9 = zw S
    /\ getr R 24 = zw ((S + 180) / 2 ^ 3 + 2147450880) /\ getr R 12 = zw (ds_lookahead Y0)
    /\ (3 <= ds_lookahead (fill_window ds) -> getr R 10 = zw strm)
    /\ sslots m' (TSL wv)
    /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4.
Proof.
  intros regs wv O1 O2 O10 O8 O9 O18 O23 O25 O26 O27 Hwv L0 HB0 Hq0 Hhw0.
  pose proof (SetDict6aA.SRI_init mem S sp p zp ds ROM HFW HROM) as HRI0.
  pose proof (SetDict6aA.SC_init mem S sp p zp ds HFW) as HK0.
  pose proof (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW) as HW0.
  pose proof (wf_ai _ _ _ HW0) as Vai.
  destruct (sd_fw regs mem ds ((waddr! (AddrA.f_deflateSetDictionary + 0x2d0)) : word) HRI0 HK0 HW0
              ltac:(rewrite L0; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia) HB0
              ltac:(apply ret_ok_even; reflexivity) O1 O2 O10)
    as (R1 & m1 & Hms1 & A2 & Hfr1 & HRI1 & HK1 & HW1 & HB1 & HagF1).
  set (s1 := fill_window ds) in *.
  destruct (first_checkA R1 m1 s1 wv HRI1 HK1 HW1 A2
              ltac:(rewrite (Hfr1 8%bv eq_refl); exact O8) ltac:(rewrite (Hfr1 9%bv eq_refl); exact O9)
              ltac:(rewrite (Hfr1 18%bv eq_refl); exact O18) ltac:(rewrite (Hfr1 23%bv eq_refl); exact O23)
              ltac:(rewrite (Hfr1 25%bv eq_refl); exact O25) ltac:(rewrite (Hfr1 26%bv eq_refl); exact O26)
              ltac:(rewrite (Hfr1 27%bv eq_refl); exact O27) Hwv)
    as (R2 & m2 & Hms2 & HRI2 & HTS2 & B2 & B8 & B9 & B24 & B12 & G32 & G42 & HLP).
  rewrite (Hfr1 3%bv eq_refl) in G32. rewrite (Hfr1 4%bv eq_refl) in G42.
  destruct (fw_props ds ltac:(pose proof (wf_wsr _ _ _ HW0); lia)
              ltac:(exact (proj1 (wf_ins _ _ _ HW0)))
              ltac:(pose proof (wf_hmask _ _ _ HW0); pose proof (wf_hsr _ _ _ HW0); lia))
    as (C1 & C2 & C3 & _).
  fold s1 in C1, C2, C3.
  assert (Hhw1 : 0 <= ds_high_water s1 <= 2 * ws).
  { pose proof (wf_wsz _ _ _ HW0) as Vw. pose proof (wf_wsz _ _ _ HW1) as Vw1.
    pose proof (hw_fw ws hs ds HW1 ltac:(rewrite Vw; lia)) as H. fold s1 in H. rewrite Vw1 in H. exact H. }
  assert (Hms : mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f_fill_window) : word) mem s6a_rom)
                  (mkst R2 (if 3 <=? ds_lookahead s1 then ((waddr! (AddrA.f_deflateSetDictionary + 0x3c0)) : word)
                            else ((waddr! (AddrA.f_deflateSetDictionary + 0x5bc)) : word)) m2 s6a_rom)).
  { eapply mstepsF_trans; [exact Hms1 | exact Hms2]. }
  destruct (Z.leb_spec 3 (ds_lookahead s1)) as [L3|L3].
  - destruct (HLP L3) as (HSR2 & HLS2).
    assert (HOI1 : OI s1).
    { unfold SetDict6uC.OI. split; [exact HW1|].
      split; [destruct (C3 ltac:(left; rewrite L0; unfold MIN_MATCH; lia)) as [C|C]; [unfold MIN_MATCH in C; lia | exact C]|].
      unfold FillWin6uA.BSI in HB1. split; [lia|]. split; [lia | exact Hhw1]. }
    destruct (ol_loopA (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) R2 m2 s1 wv HRI2 HK1 HOI1 HSR2 B12 HTS2 HLS2 L3
                ltac:(rewrite Z2Nat.id by lia; lia))
      as (R3 & m3 & Hms3 & HRI3 & HK3 & HOI3 & L33 & A3 & A103 & HSR3 & HTS3 & G33 & G43).
    pose proof HSR3 as (Q2 & Q8 & Q9 & Q18 & Q19 & Q20 & Q21 & Q22 & Q23 & Q24 & _).
    exists R3, m3. split; [eapply mstepsF_trans; [exact Hms | exact Hms3]|].
    split; [exact HRI3|]. split; [exact HK3|]. split; [exact (proj1 HOI3)|].
    split; [exact (proj2 (proj2 (proj2 (proj2 HOI3))))|]. split; [exact L33|].
    split; [exact Q2|]. split; [exact Q8|]. split; [exact Q9|]. split; [exact Q24|]. split; [exact A3|].
    split; [intros _; exact A103|]. split; [exact HTS3|].
    split; [rewrite G33; exact G32 | rewrite G43; exact G42].
  - rewrite (SetDict6uC.sdo_stay _ s1) by (unfold MIN_MATCH; lia).
    exists R2, m2. split; [exact Hms|]. split; [exact HRI2|]. split; [exact HK1|]. split; [exact HW1|].
    split; [exact Hhw1|]. split; [lia|]. split; [exact B2|]. split; [exact B8|]. split; [exact B9|].
    split; [exact B24|]. split; [exact B12|]. split; [intros; lia|]. split; [exact HTS2|].
    split; [exact G32 | exact G42].
Qed.

End SDD.
End FXG.
