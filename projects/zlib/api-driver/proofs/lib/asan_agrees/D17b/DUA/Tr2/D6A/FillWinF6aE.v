(*                          (            ,        row 33): r2 port of         D17b/D6A/FillWinF6aE.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FillWinF6aE. *)
(*                            's D6A/FillWinF6aE replayed in the footprint form (D6A/FillWinF6aK: FWF, symexF, mstepsF); the rest of this text is        's. *)
(*         (ASan deflate side,           ): fill_window on the dsl ASan image, the insert loop (f + 0x620: ins_h,
   prev[str & w_mask] and head[ins_h] each behind its shadow check; the twin of FillWin6uC.il_exit / il_step /
   il_loop) and the loop test (f + 0x758: back to f + 0x144, or out to f + 0x8ec; the twin of
   FillWin6uC.cond_run). *)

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
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DKBase6a ShadowE1 ShadowSym RtCellsA Callee6a DeflKitA6a FillWin6aA FillWinF6aD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt Ck6aProof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a CalleeFk6a FillWinF6aK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(*                   (2) (proof only): text-local OPEN form of E1/SymEx2F.symexF, word for word except that its six
   side assertions are left open (first branch idtac) and closed by their own sentences `6: fo_acc. 5: fo_sok.
   4: fo_fb. 3: fo_vb. 2: fo_pins. 1: fo_sc.` (the branch tactics word for word); method after             *)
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
Local Ltac symex_read_hook ::= sh_rd.
Local Ltac symexF_acc_hook0 ::= fwf_hook.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.
Variable ROM : (word -> option byte) -> Prop.
Variable RNG : footprint.
Hypothesis Hret : ret_ok ra.
Hypothesis HFW : fw_pre s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc FW_STK mem S sp p zp ds.
Hypothesis HF : FWF RNG S sp p zp ds.
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6a ROM.
Hypothesis HUB : FillWin6uA.ub_pre S p zp.
Hypothesis HSHW : SHW S p zp ds sp mem.
Hypothesis HAM : FWAM S p zp ds sp.

Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation LF := (FillWin6aA.LF S sp p ds).
Hypothesis HLFimg : forall x, in_franges LF x -> IMG6A_LO <= x < IMG6A_HI -> False.
Local Abbreviation RI := (FillWin6aA.RI mem S sp p zp ds ra regs0 ROM).
Local Abbreviation CSTL := (FillWin6aA.CSTL ds).
Local Abbreviation LREGSA := (FillWin6aA.LREGSA S sp).
Local Abbreviation LREGSB := (FillWinF6aD.LREGSB S sp).
Local Abbreviation ILREGSA := (FillWinF6aD.ILREGSA S p).
Local Abbreviation FWX := (FillWin6aA.FWX S sp).
Local Abbreviation SHW_RI := (FillWin6aA.SHW_RI mem S sp p zp ds ra regs0 ROM HFW HSHW HAM HLFimg).
Local Abbreviation FWX_write_other := (FillWin6aA.FWX_write_other mem S sp p zp ds HFW).
Local Abbreviation RI_ins_h := (FillWin6aA.RI_ins_h mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_insert := (FillWin6aA.RI_insert mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_updHD := (FillWin6aA.RI_updHD mem S sp p zp ds ra regs0 ROM HFW PV2 ROM_local HLFimg).
Local Abbreviation RI_updPV := (FillWin6aA.RI_updPV mem S sp p zp ds ra regs0 ROM HFW HD2 ROM_local HLFimg).

Local Ltac open_fw := open_fwpre HFW; unfold FW_STK in *.
Local Ltac apart i j := apart_of HFW i j.
Local Ltac open_slots H :=
  repeat match type of H with
         | ?A /\ ?B => let C := fresh "SL" in destruct H as [C H]; try unfold cell in C
         end.
Local Ltac open_ri HRI :=
  let Hz := fresh "Hz" in let Hfs := fresh "Hfs" in let Hfl := fresh "Hfl" in
  let MF := fresh "MF" in let MS := fresh "MS" in let MW := fresh "MW" in let MP := fresh "MP" in
  let MH := fresh "MH" in let MZ := fresh "MZ" in
  pose proof HRI as (Hz & Hfs & Hfl & MF & MS & MW & MP & MH & MZ & _);
  unfold mapped, FW_STK, dsl_SIZE, zsl_SIZE in MF, MS, MW, MP, MH, MZ;
  let Hfl1 := fresh "Hfl1" in let Hfl2 := fresh "Hfl2" in destruct Hfl as [Hfl1 Hfl2];
  unfold FillWin6aA.fl_list1, FillWin6aA.fl_list2 in Hfl1, Hfl2; cbn [FillWin6aA.slots] in Hfl1, Hfl2;
  open_slots Hfl1; open_slots Hfl2;
  let SH := fresh "SH" in pose proof (SHW_RI _ _ HRI) as SH;
  let RTC := fresh "RTC" in let TB := fresh "TB" in let SSS := fresh "SSS" in let SSW := fresh "SSW" in
  let SSP := fresh "SSP" in let SSH := fresh "SSH" in let SSZ := fresh "SSZ" in
  destruct SH as (RTC & TB & SSS & SSW & SSP & SSH & SSZ & _);
  unfold dsl_SIZE, zsl_SIZE in SSS, SSZ;
  let AMS := fresh "AMS" in let AMW := fresh "AMW" in let AMP := fresh "AMP" in let AMH := fresh "AMH" in
  let AMZ := fresh "AMZ" in
  pose proof HAM as (AMS & AMW & AMP & AMH & AMZ & _);
  unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE, zsl_SIZE in AMS, AMW, AMP, AMH, AMZ.

Local Ltac regkeep Hfr := lazymatch goal with |- getr _ ?r = _ => rewrite (Hfr r eq_refl) end.
Local Ltac open_fwx HX :=
  let H := fresh "HX" in pose proof HX as H; unfold FillWin6aA.FWX, FillWin6aA.fx_list in H;
  cbn [FillWin6aA.slots] in H; open_slots H.

(* a read of a window / head / prev element through its cells fact *)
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

(* the register goals of a run's end: kept, or the run's value *)
Local Ltac reg_goal HR Hfr :=
  first [ regkeep Hfr; assumption
        | let Ax := fresh "Ax" in lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as Ax end;
          rewrite Ax; rewrite ?szwrap32_small by lia; first [reflexivity | f_equal; lia] ].

(** the insert loop's invariant (FillWin6uC.ILINV's) *)
Definition ILINV (s : deflate_state) (str : Z) : Prop :=
  0 <= ds_hash_shift s < 32 /\ ds_hash_mask s = hs - 1 /\ ds_w_mask s = ws - 1
  /\ 0 <= str /\ ds_insert s = ds_strstart s - str /\ 0 <= ds_insert s
  /\ 0 <= ds_ins_h s < 2 ^ 31 /\ 0 <= ds_lookahead s
  /\ ds_strstart s + ds_lookahead s <= 2 * ws
  /\ (forall i, 0 <= i < 2 * ws -> 0 <= arr_get (ds_window s) i < 256)
  /\ (forall i, 0 <= i < ws -> 0 <= arr_get (ds_prev s) i < 65536)
  /\ (forall i, 0 <= i < hs -> 0 <= arr_get (ds_head s) i < 65536).

(** one pass of the insert loop (FillWin6uC.il_next's) *)
Definition il_nextA (s : deflate_state) (str : Z) : deflate_state :=
  let h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 2)) in
  let s1 := set_ins_h s h in
  let s2 := set_prev s1 (arr_set (ds_prev s1) (Z.land str (ds_w_mask s1)) (arr_get (ds_head s1) h)) in
  let s3 := set_head s2 (arr_set (ds_head s2) h (wrap16 str)) in
  set_insert s3 (ds_insert s3 - 1).

(** insert = 0 at the loop's head: straight to the loop test *)
(*                   (proof only): side-goal shapes that cost 5-8 s each in the closer sweeps (fwa_lia's div/mod tries
   over every hidden fact), proved once from HAM's band (LayoutA.amem_rng: LowMem or HighMem below 2^47) *)
Lemma shS_outk : forall c k, 0 <= c <= 5968 -> 0 <= k ->
  (S + c) / 2 ^ 3 + 2147450881 <= S + k \/ S + 5936 <= (S + c) / 2 ^ 3 + 2147450880.
Proof.
  intros c k Hc Hk. pose proof HAM as (A1 & _). unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in A1.
  destruct A1 as [[L1 L2] | [L1 L2]]; [right | left]; Z.div_mod_to_equations; lia.
Qed.
Lemma shS_top : forall c, 0 <= c <= 5968 -> (S + c) / 2 ^ 3 + 2147450881 <= 2 ^ 64.
Proof.
  intros c Hc. pose proof HAM as (A1 & _). unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in A1.
  destruct A1 as [[L1 L2] | [L1 L2]]; Z.div_mod_to_equations; lia.
Qed.
Local Ltac fwa_shape :=
  lazymatch goal with
  | |- (S + ?c) / 2 ^ 3 + 2147450881 <= S + ?k \/ S + 5936 <= (S + ?c) / 2 ^ 3 + 2147450880 =>
      apply (shS_outk c k); lia
  | |- (S + ?c) / 2 ^ 3 + 2147450881 <= 2 ^ 64 => apply (shS_top c); lia
  end.

(*                   (proof only): the runs' two costly hook goal shapes (      z73): the state's shadow bytes are
   accessible (proved once, by fwf_hook itself, for any offset) and read 0 (the shz0 fact that starts at S tried
   first); every other hook goal goes to the file's own hooks *)
Lemma shAccS : forall c, 0 <= c < 5968 -> acc_in RNG (zw ((S + c) / 2 ^ 3 + 2147450880), 1%nat).
Proof. intros c Hc. fwf_open HF HFW. fwf_hook. Qed.
Local Ltac fwf_hook_fast :=
  lazymatch goal with
  | |- acc_in RNG (zw ((S + ?c) / 2 ^ 3 + 2147450880), 1%nat) => apply (shAccS c); lia
  | _ => fwf_hook
  end.
Local Ltac sh_rd_fast :=
  lazymatch goal with
  | |- exists bs, rdn ?segs ?m (zw ((S + ?c) / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0 =>
      first [ match goal with H : shz0 segs m S ?len |- _ => apply (sh0_rd segs m S len (S + c) H); lia end
            | sh_rd ]
  | _ => sh_rd
  end.
Local Ltac symex_read_hook ::= sh_rd_fast.
Local Ltac symexF_acc_hook0 ::= fwf_hook_fast.

Lemma il_exitA : forall regs m s str,
  LREGSB regs -> ILREGSA regs s str -> ds_insert s = 0 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x644)) : word) m s6a_rom)
              (mkst R ((waddr! (AddrA.f_fill_window + 0x77c)) : word) m s6a_rom)
    /\ LREGSB R /\ getr R 12 = zw (ds_lookahead s)
    /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  intros regs m s str HL HI Hz0.
  pose proof HI as (I6 & I12 & _). rewrite Hz0 in I6.
  pose proof HL as (P2 & P9 & P18 & P19 & P20 & P23 & P24 & P25 & P26 & P27 & P1 & P30 & P31).
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCA 4%nat [true] NoReads [(6, ELit 0)] (@nil (nat * Z)) NoRegions (@nil Z) NoVals
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.
    (*                   (2) (proof only): run branches one element per sentence, last first (count        0 accesses, 0 stack-region goals, 0 side conditions; 0 = one sentence) *)
    6: fo_acc.
    5: fo_sok.
    4: fo_fb. 3: fo_vb. 2: fo_pins.
    1: fo_sc.
  all: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.   (*                    the closer sweep skips the main continuation goal (proof only) *)
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [unfold FillWinF6aD.LREGSB; repeat split; regkeep Hfr; assumption|];
    split; [regkeep Hfr; assumption | fr_weak Hfr]
  end.
Qed.

(* the pins at the insert loop's head: LREGSB's and ILREGSA's (EVar 41 insert, 42 str, 46 lookahead, 44 hash_shift,
   45 hash_mask) *)
Definition LPI : list (Z * expr) :=
  [(2, EAdd (EVar 33) (ELit (-320))); (9, EAdd (EVar 32) (ELit 180)); (18, ELit 2147450880);
   (19, EAdd (EVar 32) (ELit 172)); (20, EAdd (EVar 32) (ELit 5932)); (23, EAdd (EVar 32) (ELit 80));
   (24, EAdd (EShr (EAdd (EVar 32) (ELit 96)) 3) (ELit 2147450880));
   (25, EVar 32); (26, EAdd (EVar 32) (ELit 88)); (27, EAdd (EVar 32) (ELit 128));
   (1, EAdd (EShr (EAdd (EVar 32) (ELit 180)) 3) (ELit 2147450880)); (30, EAdd (EVar 32) (ELit 120));
   (31, EAdd (EVar 32) (ELit 112));
   (6, EVar 41); (12, EVar 46); (15, EVar 42); (17, EVar 44); (14, EVar 34); (5, EVar 45);
   (13, EAdd (EShr (EAdd (EVar 32) (ELit 5932)) 3) (ELit 2147450880));
   (16, EAdd (EShr (EAdd (EVar 32) (ELit 128)) 3) (ELit 2147450880));
   (8, ELit 2); (21, EShr (EAdd (EVar 32) (ELit 120)) 3); (22, EShr (EAdd (EVar 32) (ELit 112)) 3)].

(* one pass's reads: ins_h's shadow, window[str + 2]'s, ins_h, window[str + 2], head's field shadow, head, head[h]'s
   shadow, prev's field shadow, head[h], w_mask's shadow, prev, w_mask, prev[str & w_mask]'s shadow, insert's
   shadow *)
Definition ILR : list (option expr) :=
  [RVal (ELit 0); RVal (ELit 0); RVal (EVar 43); RVal (EApp1 0%nat (EAdd (EVar 42) (ELit 2)));
   RVal (ELit 0); RVal (EVar 36); RVal (ELit 0); RVal (ELit 0); RVal (EVar 48);
   RVal (ELit 0); RVal (EVar 35); RVal (EVar 47); RVal (ELit 0); RVal (ELit 0)].

Local Ltac run_il s str X dirs :=
  let pins := eval vm_compute in LPI in
  let rdv := eval vm_compute in ILR in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCA 60%nat dirs rdv pins
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 65537); (42%nat, 65537); (43%nat, 2 ^ 31);
       (44%nat, 32); (45%nat, 65536); (46%nat, 65537); (47%nat, 65536); (48%nat, 65536)] NoRegions
      [S; sp; W; PV; HD; strm; INP; ws; hs; ds_insert s; str; ds_ins_h s; ds_hash_shift s; ds_hash_mask s;
       ds_lookahead s; ds_w_mask s; pb (ds_head s) X] NoVals
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.

Local Ltac open_il m s HRI HK HL HI HIV :=
  open_fw;
  let Kwl := fresh "Kwl" in let Kpl := fresh "Kpl" in let Khl := fresh "Khl" in let Kin := fresh "Kin" in
  let Kwr := fresh "Kwr" in let Kws := fresh "Kws" in let Khs := fresh "Khs" in
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs);
  let AMB := fresh "AMB" in pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB;
  let UB := fresh "UB" in pose proof HUB as UB;
  destruct UB as [US8 US1 UST1 UST8 UHD2 UPV2 UINP];
  pose proof HL as (P2 & P9 & P18 & P19 & P20 & P23 & P24 & P25 & P26 & P27 & P1 & P30 & P31);
  pose proof HI as (I6 & I12 & I15 & I17 & I14 & I5 & I13 & I16 & I8 & I21 & I22);
  pose proof HIV as (Vsh & Vhm & Vwm & Vstr & Vins & Vins0 & Vih & Vlook & Vsl & Hwb & Hpb & Hhb);
  open_ri HRI;
  lazymatch goal with Hz : zst _ _ _ _ _ _ _ _ _ |- _ =>
    let C120 := fresh "C120" in let C88 := fresh "C88" in let C112 := fresh "C112" in let C5932 := fresh "C5932" in
    let C128 := fresh "C128" in
    cellS Hz dsl_head C120; cellS Hz dsl_w_mask C88; cellS Hz dsl_prev C112; cellS Hz dsl_insert C5932;
    cellS Hz dsl_ins_h C128;
    unfold cell in C120, C88, C112, C5932, C128;
    let Hwin := fresh "Hwin" in let Hhead := fresh "Hhead" in
    pose proof Hz as (_ & Hwin & Hprev & Hhead & _);
    unfold dsl_windowA in Hwin; rewrite Kwl in Hwin; unfold dsl_prevA in Hprev; rewrite Kpl in Hprev;
    unfold dsl_headA in Hhead; rewrite Khl in Hhead;
    assert (Hcw : cells s6a_segs m W 1 1 (2 * ws) (wb (ds_window s)));
    [ refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hwin); intros i Hi; symmetry; apply wb_get; [|rewrite Kwl; exact Hi];
      intros j Hj; apply Hwb; rewrite <- Kwl; exact Hj | ];
    assert (Hch : cells s6a_segs m HD 2 2 hs (pb (ds_head s)));
    [ refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hhead); intros i Hi; symmetry; apply pb_get; [|rewrite Khl; exact Hi];
      intros j Hj; apply Hhb; rewrite <- Khl; exact Hj | ];
    clear Hwin
  end;
  apart 1%nat 3%nat; apart 1%nat 4%nat; apart 3%nat 4%nat.

(* the pass touches no frame slot: drop the frame's facts before the walk *)
Local Ltac il_trim :=
  repeat match goal with H : rdn _ _ (zw (sp + _)) _ = _ |- _ => clear H end.

(* lia through the shadow divisions, with the facts that carry a division of their own set aside *)
Local Ltac div_lia :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  repeat match goal with H : hidden ((0 <= _ /\ _ <= 2147450880) \/ _) |- _ => unfold hidden in H end;
  Z.div_mod_to_equations; lia.

(* a side goal of the pass, without fwa_lia's per-disjunction retries *)
Local Ltac il_close :=
  cbn [fam] in *; change (2 ^ 1) with 2 in *;
  first [ assumption | fam_bounds | sh_rd | symex_read_auto | symex_sok_auto | symex_store_auto | zcond_close | cells_rd
        | rewrite ?Z.mod_small by lia; first [cells_rd | sh_rd]
        | rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | div_lia
        | fwa_unhide; lia ].

(* lia with at most one of the hidden disjunctions (a separation needs one; all of them at once is 2^k cases) *)
Local Ltac hlia := first [ lia | match goal with H : hidden ?P |- _ => solve [pose proof (H : P); lia] end ].

(* a pass's end (FillWin6uC.il_fin's): the four stores (ins_h, prev[Y], head[X], insert) as il_nextA's four updates *)
Local Ltac il_finA s str X Y s1 s2 s3 :=
  lazymatch goal with
  | HRI : RI ?m s, HK : FillWin6aA.CSTL _ s, HX : FillWin6aA.FWX _ _ ?m,
    Hprev : cells _ ?m _ 2 2 _ (arr_get (ds_prev s)), Hhd : cells _ ?m _ 2 2 _ (arr_get (ds_head s)),
    Hhb : forall i, _ -> 0 <= arr_get (ds_head s) i < 65536, Hpb : forall i, _ -> 0 <= arr_get (ds_prev s) i < 65536,
    Kpl : arr_len (ds_prev s) = _, Khl : arr_len (ds_head s) = _,
    HR : regs_ok _ _ ?R, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    eexists R, _; split; [exact Hms|];
    rewrite (Z_to_le_bytes_eqm 2 (pb (ds_head s) X) (arr_get (ds_head s) X))
      by (unfold pb; change (2 ^ (8 * Z.of_nat 2)) with 65536; rewrite !Z.mod_mod by lia; reflexivity);
    rewrite (Z_to_le_bytes_eqm 2 str (wrap16 str))
      by (rewrite wrap16_mod; change (2 ^ (8 * Z.of_nat 2)) with (2 ^ 16); rewrite Z.mod_mod by lia; reflexivity);
    rewrite (szwrap32_small (ds_insert s + -1)) by lia;
    let HRI1 := fresh "HRI1" in let HK1 := fresh "HK1" in
    pose proof (RI_ins_h m s X HRI HK) as HRI1; fold s1 in HRI1;
    pose proof (FillWin6aA.CSTL_ins_h ds s X HK) as HK1; fold s1 in HK1;
    let Hp1 := fresh "Hp1" in
    assert (Hp1 : cells s6a_segs (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) PV 2 2 ws (arr_get (ds_prev s)))
      by (apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; hlia); exact Hprev);
    let Hp2 := fresh "Hp2" in
    pose proof (cells_write_cell s6a_segs _ PV 2 2 ws (arr_get (ds_prev s)) Y (arr_get (ds_head s) X) Hp1
                  ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hp2;
    replace (PV + 2 * Y) with (PV + Y * 2 ^ 1) in Hp2 by lia;
    let HRI2 := fresh "HRI2" in let HK2 := fresh "HK2" in
    assert (HRI2 : RI (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1))
                         (Z_to_le_bytes 2 (arr_get (ds_head s) X))) s2);
    [ eapply (RI_updPV _ _ s1 _ HRI1 HK1);
      [ apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl | apply sub_franges_here; cbn; lia]
      | intros x Hx; apply wbytes_grows; exact Hx
      | rewrite arr_len_set; subst s1; dsred; exact Kpl
      | refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hp2); intros i Hi; cbn beta; subst s1; dsred;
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
        let HRI3 := fresh "HRI3" in let HK3 := fresh "HK3" in
        assert (HRI3 : RI (wbytes (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1))
                                     (Z_to_le_bytes 2 (arr_get (ds_head s) X)))
                             (zw (HD + X * 2 ^ 1)) (Z_to_le_bytes 2 (wrap16 str))) s3);
        [ eapply (RI_updHD _ _ s2 _ HRI2 HK2);
          [ apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl | apply sub_franges_here; cbn; lia]
          | intros x Hx; apply wbytes_grows; exact Hx
          | rewrite arr_len_set; subst s2 s1; dsred; exact Khl
          | refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hh3); intros i Hi; cbn beta; subst s2 s1; dsred;
            rewrite arr_get_set; unfold arr_inb; rewrite Khl;
            destruct (Z.eqb_spec X i), (Z.eqb_spec i X), (Z.leb_spec 0 X), (Z.ltb_spec X hs);
              cbn [andb]; try reflexivity; lia ]
        | assert (HK3 : FillWin6aA.CSTL ds s3)
            by (apply FillWin6aA.CSTL_set_head; [exact HK2 | rewrite arr_len_set; subst s2 s1; dsred; exact Khl]);
          replace (ds_insert s + -1) with (ds_insert s3 - 1) by (subst s3 s2 s1; dsred; lia);
          split; [apply RI_insert; [exact HRI3 | exact HK3]|];
          split; [apply FillWin6aA.CSTL_insert; exact HK3|];
          split;
          [ repeat (apply FWX_write_other; [| lia | rewrite ?length_Z_to_le_bytes; lia | rewrite ?length_Z_to_le_bytes; hlia]);
            exact HX |];
          split; [unfold FillWinF6aD.LREGSB; repeat split; regkeep Hfr; assumption|];
          split;
          [ unfold FillWinF6aD.ILREGSA; subst s3 s2 s1; dsred; repeat split; reg_goal HR Hfr
          | split; [| fr_weak Hfr];
            unfold ILINV; subst s3 s2 s1; dsred;
            repeat match goal with |- _ /\ _ => split end; try lia;
            first
              [ assumption
              | let i := fresh "i" in let Hi := fresh "Hi" in
                intros i Hi; rewrite arr_get_set;
                destruct (_ && _);
                [ first [ apply Hhb; lia | pose proof (wrap16_range str); lia ]
                | first [ apply Hpb; exact Hi | apply Hhb; exact Hi ] ] ] ] ] ] ]
  end.

(* the pass's hash, update_hash's value, and il_nextA's three intermediate states named *)
Local Ltac il_post s str :=
  apart 0%nat 1%nat; apart 0%nat 3%nat; apart 0%nat 4%nat; fwa_hide;
  set (F := fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) in *;
  set (X := Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s)) (F 0%nat (str + 2))) (ds_hash_mask s)) in *;
  set (Y := Z.land str (ds_w_mask s)) in *;
  lazymatch goal with Hwb : forall i, _ -> 0 <= arr_get (ds_window s) i < 256, Kwl : arr_len (ds_window s) = _ |- _ =>
    let EX := fresh "EX" in
    assert (EX : X = update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 2)));
    [ subst X F; cbn [fam];
      rewrite (wb_get (ds_window s) ltac:(intros j Hj; apply Hwb; rewrite <- Kwl; exact Hj)) by (rewrite Kwl; lia);
      apply update_hash_sllw; try reflexivity; lia
    | unfold il_nextA; rewrite <- EX;
      set (s1 := set_ins_h s X);
      set (s2 := set_prev s1 (arr_set (ds_prev s1) (Z.land str (ds_w_mask s1)) (arr_get (ds_head s1) X)));
      set (s3 := set_head s2 (arr_set (ds_head s2) X (wrap16 str)));
      il_finA s str X Y s1 s2 s3 ]
  end.

(*                   (proof only): il_post one step per sentence (il_pre, then il_finA's steps il_s1 .. il_s19 word for
   word; each binds the hypotheses it needs by type, as il_finA's lazymatch does) *)
Local Ltac il_pre s str :=
  apart 0%nat 1%nat; apart 0%nat 3%nat; apart 0%nat 4%nat; fwa_hide;
  set (F := fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) in *;
  set (X := Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s)) (F 0%nat (str + 2))) (ds_hash_mask s)) in *;
  set (Y := Z.land str (ds_w_mask s)) in *;
  lazymatch goal with Hwb : forall i, _ -> 0 <= arr_get (ds_window s) i < 256, Kwl : arr_len (ds_window s) = _ |- _ =>
    let EX := fresh "EX" in
    assert (EX : X = update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 2)));
    [ subst X F; cbn [fam];
      rewrite (wb_get (ds_window s) ltac:(intros j Hj; apply Hwb; rewrite <- Kwl; exact Hj)) by (rewrite Kwl; lia);
      apply update_hash_sllw; try reflexivity; lia
    | unfold il_nextA; rewrite <- EX;
      set (s1 := set_ins_h s X);
      set (s2 := set_prev s1 (arr_set (ds_prev s1) (Z.land str (ds_w_mask s1)) (arr_get (ds_head s1) X)));
      set (s3 := set_head s2 (arr_set (ds_head s2) X (wrap16 str))) ]
  end.
Local Ltac il_s1 s str X Y s1 s2 s3 :=
  lazymatch goal with HR : regs_ok _ _ ?R, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    eexists R, _; split; [exact Hms|] end;
  rewrite (Z_to_le_bytes_eqm 2 (pb (ds_head s) X) (arr_get (ds_head s) X))
    by (unfold pb; change (2 ^ (8 * Z.of_nat 2)) with 65536; rewrite !Z.mod_mod by lia; reflexivity);
  rewrite (Z_to_le_bytes_eqm 2 str (wrap16 str))
    by (rewrite wrap16_mod; change (2 ^ (8 * Z.of_nat 2)) with (2 ^ 16); rewrite Z.mod_mod by lia; reflexivity);
  rewrite (szwrap32_small (ds_insert s + -1)) by lia.
Local Ltac il_s2 s str X Y s1 s2 s3 :=
  lazymatch goal with HRI : RI ?m s, HK : FillWin6aA.CSTL _ s |- _ =>
    pose proof (RI_ins_h m s X HRI HK) as HRI1; fold s1 in HRI1;
    pose proof (FillWin6aA.CSTL_ins_h ds s X HK) as HK1; fold s1 in HK1 end.
Local Ltac il_s3 s str X Y s1 s2 s3 :=
  lazymatch goal with HRI : RI ?m s, Hprev : cells _ ?m _ 2 2 _ (arr_get (ds_prev s)) |- _ =>
    assert (Hp1 : cells s6a_segs (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) PV 2 2 ws (arr_get (ds_prev s)))
      by (apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; hlia); exact Hprev) end.
Local Ltac il_s4 s str X Y s1 s2 s3 Hp1 :=
  pose proof (cells_write_cell s6a_segs _ PV 2 2 ws (arr_get (ds_prev s)) Y (arr_get (ds_head s) X) Hp1
                ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hp2;
  replace (PV + 2 * Y) with (PV + Y * 2 ^ 1) in Hp2 by lia.
Local Ltac il_s5 s str X Y s1 s2 s3 :=
  lazymatch goal with HRI : RI ?m s |- _ =>
    assert (HRI2 : RI (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1))
                         (Z_to_le_bytes 2 (arr_get (ds_head s) X))) s2) end.
Local Ltac il_s6 s str X Y s1 s2 s3 HRI1 HK1 := eapply (RI_updPV _ _ s1 _ HRI1 HK1).
Local Ltac il_s6a :=
  apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl | apply sub_franges_here; cbn; lia].
Local Ltac il_s6b := intros x Hx; apply wbytes_grows; exact Hx.
Local Ltac il_s6c s str X Y s1 s2 s3 :=
  lazymatch goal with Kpl : arr_len (ds_prev s) = _ |- _ => rewrite arr_len_set; subst s1; dsred; exact Kpl end.
Local Ltac il_s6d s str X Y s1 s2 s3 Hp2 :=
  lazymatch goal with Kpl : arr_len (ds_prev s) = _ |- _ =>
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hp2); intros i Hi; cbn beta; subst s1; dsred;
    subst Y; rewrite arr_get_set; unfold arr_inb; rewrite Kpl;
    destruct (Z.eqb_spec (Z.land str (ds_w_mask s)) i), (Z.eqb_spec i (Z.land str (ds_w_mask s))),
             (Z.leb_spec 0 (Z.land str (ds_w_mask s))), (Z.ltb_spec (Z.land str (ds_w_mask s)) ws);
      cbn [andb]; try reflexivity; lia end.
Local Ltac il_s7 s str X Y s1 s2 s3 HK1 :=
  lazymatch goal with Kpl : arr_len (ds_prev s) = _ |- _ =>
    assert (HK2 : FillWin6aA.CSTL ds s2)
      by (apply FillWin6aA.CSTL_set_prev; [exact HK1 | rewrite arr_len_set; subst s1; dsred; exact Kpl]) end.
Local Ltac il_s8 s str X Y s1 s2 s3 :=
  lazymatch goal with HRI : RI ?m s |- _ =>
    assert (Hh2 : cells s6a_segs (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1))
                                   (Z_to_le_bytes 2 (arr_get (ds_head s) X))) HD 2 2 hs (arr_get (ds_head s))) end.
Local Ltac il_s9a s str X Y s1 s2 s3 :=
  apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; hlia).
Local Ltac il_s9b s str X Y s1 s2 s3 :=
  lazymatch goal with HRI : RI ?m s, Hhd : cells _ ?m _ 2 2 _ (arr_get (ds_head s)) |- _ =>
    apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; hlia); exact Hhd end.
Local Ltac il_s10 s str X Y s1 s2 s3 Hh2 :=
  pose proof (cells_write_cell s6a_segs _ HD 2 2 hs (arr_get (ds_head s)) X (wrap16 str) Hh2
                ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hh3;
  replace (HD + 2 * X) with (HD + X * 2 ^ 1) in Hh3 by lia.
Local Ltac il_s11 s str X Y s1 s2 s3 :=
  lazymatch goal with HRI : RI ?m s |- _ =>
    assert (HRI3 : RI (wbytes (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1))
                                 (Z_to_le_bytes 2 (arr_get (ds_head s) X)))
                         (zw (HD + X * 2 ^ 1)) (Z_to_le_bytes 2 (wrap16 str))) s3) end.
Local Ltac il_s12 s str X Y s1 s2 s3 HRI2 HK2 := eapply (RI_updHD _ _ s2 _ HRI2 HK2).
Local Ltac il_s12c s str X Y s1 s2 s3 :=
  lazymatch goal with Khl : arr_len (ds_head s) = _ |- _ => rewrite arr_len_set; subst s2 s1; dsred; exact Khl end.
Local Ltac il_s12d s str X Y s1 s2 s3 Hh3 :=
  lazymatch goal with Khl : arr_len (ds_head s) = _ |- _ =>
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hh3); intros i Hi; cbn beta; subst s2 s1; dsred;
    rewrite arr_get_set; unfold arr_inb; rewrite Khl;
    destruct (Z.eqb_spec X i), (Z.eqb_spec i X), (Z.leb_spec 0 X), (Z.ltb_spec X hs);
      cbn [andb]; try reflexivity; lia end.
Local Ltac il_s13 s str X Y s1 s2 s3 HK2 :=
  lazymatch goal with Khl : arr_len (ds_head s) = _ |- _ =>
    assert (HK3 : FillWin6aA.CSTL ds s3)
      by (apply FillWin6aA.CSTL_set_head; [exact HK2 | rewrite arr_len_set; subst s2 s1; dsred; exact Khl]) end;
  replace (ds_insert s + -1) with (ds_insert s3 - 1) by (subst s3 s2 s1; dsred; lia).
Local Ltac il_s14 HRI3 HK3 := split; [apply RI_insert; [exact HRI3 | exact HK3]|].
Local Ltac il_s15 HK3 := split; [apply FillWin6aA.CSTL_insert; exact HK3|].
Local Ltac il_s16 s str X Y s1 s2 s3 :=
  lazymatch goal with HRI : RI ?m s, HX : FillWin6aA.FWX _ _ ?m |- _ =>
    split;
    [ repeat (apply FWX_write_other; [| lia | rewrite ?length_Z_to_le_bytes; lia | rewrite ?length_Z_to_le_bytes; hlia]);
      exact HX |] end.
Local Ltac il_s17 :=
  lazymatch goal with Hfr : forall r : reg, _ |- _ =>
    split; [unfold FillWinF6aD.LREGSB; repeat split; regkeep Hfr; assumption|] end.
Local Ltac il_s18 s str X Y s1 s2 s3 :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _ |- _ =>
    unfold FillWinF6aD.ILREGSA; subst s3 s2 s1; dsred; repeat split; reg_goal HR Hfr end.
Local Ltac il_s19 s str X Y s1 s2 s3 :=
  lazymatch goal with Hfr : forall r : reg, _,
    Hhb : forall i, _ -> 0 <= arr_get (ds_head s) i < 65536, Hpb : forall i, _ -> 0 <= arr_get (ds_prev s) i < 65536 |- _ =>
    split; [| fr_weak Hfr];
    unfold ILINV; subst s3 s2 s1; dsred;
    repeat match goal with |- _ /\ _ => split end; try lia;
    first
      [ assumption
      | let i := fresh "i" in let Hi := fresh "Hi" in
        intros i Hi; rewrite arr_get_set;
        destruct (_ && _);
        [ first [ apply Hhb; lia | pose proof (wrap16_range str); lia ]
        | first [ apply Hpb; exact Hi | apply Hhb; exact Hi ] ] ] end.

(** one pass of the insert loop: back to its head while lookahead + insert stays >= 3, else to the loop test *)
(*                   (proof only): il_stepA's Qed (2.1-2.2 s) cut at its case split: one Section lemma per case,
   each il_stepA's statement verbatim with the case as a premise and il_stepA's proof with the other case closed;
   il_stepA from the two *)
Lemma il_stepA_brk : forall regs m s str, ds_lookahead s + ds_insert s - 1 < 3 ->
  RI m s -> CSTL s -> FWX m -> LREGSB regs -> ILREGSA regs s str -> ILINV s str ->
  ds_insert s <> 0 -> 3 <= ds_lookahead s + ds_insert s ->
  let s4 := il_nextA s str in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x644)) : word) m s6a_rom)
                 (mkst R (if ds_lookahead s4 + ds_insert s4 <? 3 then ((waddr! (AddrA.f_fill_window + 0x77c)) : word)
                          else ((waddr! (AddrA.f_fill_window + 0x644)) : word)) m' s6a_rom)
    /\ RI m' s4 /\ CSTL s4 /\ FWX m' /\ LREGSB R /\ ILREGSA R s4 (str + 1) /\ ILINV s4 (str + 1)
    /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  intros regs m s str R30P HRI HK HX HL HI HIV Hnz Hbig s4. open_il m s HRI HK HL HI HIV. il_trim.
  try clear Hfs. try clear MF. try clear MZ. try clear SSZ. try clear AMZ. try clear RTC. try clear TB.
  (* the hash as the run computes it, kept unfolded so lia sees one atom in the facts and the goals *)
  pose proof (land_mask_range (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s))
                (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s)) 0%nat (str + 2)))
                (ds_hash_mask s) ltac:(lia)) as HXr.
  pose proof (pb_range (ds_head s) (Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s))
                (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s)) 0%nat (str + 2)))
                (ds_hash_mask s))) as HhX.
  pose proof (land_mask_range str (ds_w_mask s) ltac:(lia)) as HY.
  clear HROM. fwa_hide.
  subst s4.
  replace (ds_lookahead (il_nextA s str) + ds_insert (il_nextA s str)) with (ds_lookahead s + ds_insert s - 1)
    by (unfold il_nextA; dsred; lia).
  destruct (Z.ltb_spec (ds_lookahead s + ds_insert s - 1) 3) as [Brk|Cont].
  - run_il s str (Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s))
                (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s)) 0%nat (str + 2)))
                (ds_hash_mask s)) [false; false; false; false; false; false; false; false; false; false].
    (*                   (2) (proof only): run branches one element per sentence, last first (count        18 accesses, 17 stack-region goals, 33 side conditions; 0 = one sentence) *)
    6: fo_acc_pre.
    23: try symexF_acc. 22: try symexF_acc. 21: try symexF_acc. 20: try symexF_acc.
    19: try symexF_acc. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc.
    15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc.
    11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc.
    7: try symexF_acc. 6: try symexF_acc.
    5: fo_sok_pre.
    21: fo_sok_one. 20: fo_sok_one. 19: fo_sok_one. 18: fo_sok_one.
    17: fo_sok_one. 16: fo_sok_one. 15: fo_sok_one. 14: fo_sok_one.
    13: fo_sok_one. 12: fo_sok_one. 11: fo_sok_one. 10: fo_sok_one.
    9: fo_sok_one. 8: fo_sok_one. 7: fo_sok_one. 6: fo_sok_one.
    5: fo_sok_one.
    4: fo_fb. 3: fo_vb. 2: fo_pins.
    1: fo_sc_pre.
    33: symex_cbn; symex_auto. 32: symex_cbn; symex_auto. 31: symex_cbn; symex_auto. 30: symex_cbn; symex_auto.
    29: symex_cbn; symex_auto. 28: symex_cbn; symex_auto. 27: symex_cbn; symex_auto. 26: symex_cbn; symex_auto.
    25: symex_cbn; symex_auto. 24: symex_cbn; symex_auto. 23: symex_cbn; symex_auto. 22: symex_cbn; symex_auto.
    21: symex_cbn; symex_auto. 20: symex_cbn; symex_auto. 19: symex_cbn; symex_auto. 18: symex_cbn; symex_auto.
    17: symex_cbn; symex_auto. 16: symex_cbn; symex_auto. 15: symex_cbn; symex_auto. 14: symex_cbn; symex_auto.
    13: symex_cbn; symex_auto. 12: symex_cbn; symex_auto. 11: symex_cbn; symex_auto. 10: symex_cbn; symex_auto.
    9: symex_cbn; symex_auto. 8: symex_cbn; symex_auto. 7: symex_cbn; symex_auto. 6: symex_cbn; symex_auto.
    5: symex_cbn; symex_auto. 4: symex_cbn; symex_auto. 3: symex_cbn; symex_auto. 2: symex_cbn; symex_auto.
    1: symex_cbn; symex_auto.
    (*                   (proof only): the closer sweep one sentence per goal, last first (25 goals, the main goal included); the old sweep after them *)
    25: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    24: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    23: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    22: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    21: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    20: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    19: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    18: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    17: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    16: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    15: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    14: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    13: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    12: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    11: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    10: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    all: try solve [il_close].
    il_pre s str.
    il_s1 s str X Y s1 s2 s3.
    il_s2 s str X Y s1 s2 s3.
    il_s3 s str X Y s1 s2 s3.
    il_s4 s str X Y s1 s2 s3 Hp1.
    il_s5 s str X Y s1 s2 s3.
    il_s6 s str X Y s1 s2 s3 HRI1 HK1.
    il_s6a. il_s6b.
    il_s6c s str X Y s1 s2 s3.
    il_s6d s str X Y s1 s2 s3 Hp2.
    il_s7 s str X Y s1 s2 s3 HK1.
    il_s8 s str X Y s1 s2 s3.
    il_s9a s str X Y s1 s2 s3.
    il_s9b s str X Y s1 s2 s3.
    il_s10 s str X Y s1 s2 s3 Hh2.
    il_s11 s str X Y s1 s2 s3.
    il_s12 s str X Y s1 s2 s3 HRI2 HK2.
    il_s6a. il_s6b.
    il_s12c s str X Y s1 s2 s3.
    il_s12d s str X Y s1 s2 s3 Hh3.
    il_s13 s str X Y s1 s2 s3 HK2.
    il_s14 HRI3 HK3. il_s15 HK3.
    il_s16 s str X Y s1 s2 s3.
    il_s17.
    split.
    il_s18 s str X Y s1 s2 s3.
    il_s19 s str X Y s1 s2 s3.
  - exfalso; clear - R30P Cont; lia.
Qed.

Lemma il_stepA_cont : forall regs m s str, 3 <= ds_lookahead s + ds_insert s - 1 ->
  RI m s -> CSTL s -> FWX m -> LREGSB regs -> ILREGSA regs s str -> ILINV s str ->
  ds_insert s <> 0 -> 3 <= ds_lookahead s + ds_insert s ->
  let s4 := il_nextA s str in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x644)) : word) m s6a_rom)
                 (mkst R (if ds_lookahead s4 + ds_insert s4 <? 3 then ((waddr! (AddrA.f_fill_window + 0x77c)) : word)
                          else ((waddr! (AddrA.f_fill_window + 0x644)) : word)) m' s6a_rom)
    /\ RI m' s4 /\ CSTL s4 /\ FWX m' /\ LREGSB R /\ ILREGSA R s4 (str + 1) /\ ILINV s4 (str + 1)
    /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  intros regs m s str R30P HRI HK HX HL HI HIV Hnz Hbig s4. open_il m s HRI HK HL HI HIV. il_trim.
  try clear Hfs. try clear MF. try clear MZ. try clear SSZ. try clear AMZ. try clear RTC. try clear TB.
  (* the hash as the run computes it, kept unfolded so lia sees one atom in the facts and the goals *)
  pose proof (land_mask_range (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s))
                (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s)) 0%nat (str + 2)))
                (ds_hash_mask s) ltac:(lia)) as HXr.
  pose proof (pb_range (ds_head s) (Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s))
                (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s)) 0%nat (str + 2)))
                (ds_hash_mask s))) as HhX.
  pose proof (land_mask_range str (ds_w_mask s) ltac:(lia)) as HY.
  clear HROM. fwa_hide.
  subst s4.
  replace (ds_lookahead (il_nextA s str) + ds_insert (il_nextA s str)) with (ds_lookahead s + ds_insert s - 1)
    by (unfold il_nextA; dsred; lia).
  destruct (Z.ltb_spec (ds_lookahead s + ds_insert s - 1) 3) as [Brk|Cont].
  - exfalso; clear - R30P Brk; lia.
  - run_il s str (Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s))
                (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s)) 0%nat (str + 2)))
                (ds_hash_mask s)) [false; false; false; false; false; false; false; false; false; true].
    (*                   (2) (proof only): run branches one element per sentence, last first (count        18 accesses, 17 stack-region goals, 33 side conditions; 0 = one sentence) *)
    6: fo_acc_pre.
    23: try symexF_acc. 22: try symexF_acc. 21: try symexF_acc. 20: try symexF_acc.
    19: try symexF_acc. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc.
    15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc.
    11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc.
    7: try symexF_acc. 6: try symexF_acc.
    5: fo_sok_pre.
    21: fo_sok_one. 20: fo_sok_one. 19: fo_sok_one. 18: fo_sok_one.
    17: fo_sok_one. 16: fo_sok_one. 15: fo_sok_one. 14: fo_sok_one.
    13: fo_sok_one. 12: fo_sok_one. 11: fo_sok_one. 10: fo_sok_one.
    9: fo_sok_one. 8: fo_sok_one. 7: fo_sok_one. 6: fo_sok_one.
    5: fo_sok_one.
    4: fo_fb. 3: fo_vb. 2: fo_pins.
    1: fo_sc_pre.
    33: symex_cbn; symex_auto. 32: symex_cbn; symex_auto. 31: symex_cbn; symex_auto. 30: symex_cbn; symex_auto.
    29: symex_cbn; symex_auto. 28: symex_cbn; symex_auto. 27: symex_cbn; symex_auto. 26: symex_cbn; symex_auto.
    25: symex_cbn; symex_auto. 24: symex_cbn; symex_auto. 23: symex_cbn; symex_auto. 22: symex_cbn; symex_auto.
    21: symex_cbn; symex_auto. 20: symex_cbn; symex_auto. 19: symex_cbn; symex_auto. 18: symex_cbn; symex_auto.
    17: symex_cbn; symex_auto. 16: symex_cbn; symex_auto. 15: symex_cbn; symex_auto. 14: symex_cbn; symex_auto.
    13: symex_cbn; symex_auto. 12: symex_cbn; symex_auto. 11: symex_cbn; symex_auto. 10: symex_cbn; symex_auto.
    9: symex_cbn; symex_auto. 8: symex_cbn; symex_auto. 7: symex_cbn; symex_auto. 6: symex_cbn; symex_auto.
    5: symex_cbn; symex_auto. 4: symex_cbn; symex_auto. 3: symex_cbn; symex_auto. 2: symex_cbn; symex_auto.
    1: symex_cbn; symex_auto.
    (*                   (proof only): the closer sweep one sentence per goal, last first (25 goals, the main goal included); the old sweep after them *)
    25: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    24: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    23: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    22: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    21: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    20: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    19: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    18: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    17: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    16: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    15: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    14: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    13: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    12: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    11: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    10: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    all: try solve [il_close].
    il_pre s str.
    il_s1 s str X Y s1 s2 s3.
    il_s2 s str X Y s1 s2 s3.
    il_s3 s str X Y s1 s2 s3.
    il_s4 s str X Y s1 s2 s3 Hp1.
    il_s5 s str X Y s1 s2 s3.
    il_s6 s str X Y s1 s2 s3 HRI1 HK1.
    il_s6a. il_s6b.
    il_s6c s str X Y s1 s2 s3.
    il_s6d s str X Y s1 s2 s3 Hp2.
    il_s7 s str X Y s1 s2 s3 HK1.
    il_s8 s str X Y s1 s2 s3.
    il_s9a s str X Y s1 s2 s3.
    il_s9b s str X Y s1 s2 s3.
    il_s10 s str X Y s1 s2 s3 Hh2.
    il_s11 s str X Y s1 s2 s3.
    il_s12 s str X Y s1 s2 s3 HRI2 HK2.
    il_s6a. il_s6b.
    il_s12c s str X Y s1 s2 s3.
    il_s12d s str X Y s1 s2 s3 Hh3.
    il_s13 s str X Y s1 s2 s3 HK2.
    il_s14 HRI3 HK3. il_s15 HK3.
    il_s16 s str X Y s1 s2 s3.
    il_s17.
    split.
    il_s18 s str X Y s1 s2 s3.
    il_s19 s str X Y s1 s2 s3.
Qed.

Lemma il_stepA : forall regs m s str,
  RI m s -> CSTL s -> FWX m -> LREGSB regs -> ILREGSA regs s str -> ILINV s str ->
  ds_insert s <> 0 -> 3 <= ds_lookahead s + ds_insert s ->
  let s4 := il_nextA s str in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x644)) : word) m s6a_rom)
                 (mkst R (if ds_lookahead s4 + ds_insert s4 <? 3 then ((waddr! (AddrA.f_fill_window + 0x77c)) : word)
                          else ((waddr! (AddrA.f_fill_window + 0x644)) : word)) m' s6a_rom)
    /\ RI m' s4 /\ CSTL s4 /\ FWX m' /\ LREGSB R /\ ILREGSA R s4 (str + 1) /\ ILINV s4 (str + 1)
    /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  intros regs m s str.
  assert (R30D : ds_lookahead s + ds_insert s - 1 < 3 \/ 3 <= ds_lookahead s + ds_insert s - 1) by lia.
  destruct R30D as [R30P | R30P].
  - exact (il_stepA_brk regs m s str R30P).
  - exact (il_stepA_cont regs m s str R30P).
Qed.

(** the whole insert loop: fill_window_insert, from its head to the loop test *)
Lemma il_loopA : forall n regs m s str,
  ds_insert s = Z.of_nat n ->
  RI m s -> CSTL s -> FWX m -> LREGSB regs -> ILREGSA regs s str -> ILINV s str ->
  (ds_insert s <> 0 -> 3 <= ds_lookahead s + ds_insert s) ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x644)) : word) m s6a_rom)
                 (mkst R ((waddr! (AddrA.f_fill_window + 0x77c)) : word) m' s6a_rom)
    /\ RI m' (fill_window_insert (Z.to_nat (ds_insert s)) s str)
    /\ CSTL (fill_window_insert (Z.to_nat (ds_insert s)) s str)
    /\ FWX m' /\ LREGSB R /\ getr R 12 = zw (ds_lookahead s)
    /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  induction n as [|n IH]; intros regs m s str Hn HRI HK HX HL HIL HIV Hbig.
  - destruct (il_exitA regs m s str HL HIL ltac:(lia)) as (R & Hms & HL' & A12 & Hfr).
    exists R, m. rewrite Hn. change (Z.to_nat (Z.of_nat 0)) with 0%nat. cbn [fill_window_insert].
    split; [exact Hms|]. split; [exact HRI|]. split; [exact HK|]. split; [exact HX|]. split; [exact HL'|].
    split; [exact A12 | exact Hfr].
  - assert (Hnz : ds_insert s <> 0) by lia. specialize (Hbig Hnz).
    destruct (il_stepA regs m s str HRI HK HX HL HIL HIV Hnz Hbig)
      as (R1 & m1 & Hms1 & HRI1 & HK1 & HX1 & HL1 & HIL1 & HIV1 & Hfr1).
    rewrite (fill_window_insert_step (ds_insert s) s str) by lia.
    replace (ds_insert s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
    change (str + (MIN_MATCH - 1)) with (str + 2). cbv zeta.
    lazymatch goal with |- context [fill_window_insert _ ?s4v (str + 1)] => change s4v with (il_nextA s str) end.
    lazymatch goal with |- context [if ?c <? MIN_MATCH then ?s4v else _] =>
      change s4v with (il_nextA s str); change c with (ds_lookahead (il_nextA s str) + ds_insert (il_nextA s str)) end.
    set (s4 := il_nextA s str) in *. unfold MIN_MATCH.
    assert (EL4 : ds_lookahead s4 = ds_lookahead s) by (subst s4; unfold il_nextA; dsred; reflexivity).
    destruct (Z.ltb_spec (ds_lookahead s4 + ds_insert s4) 3) as [Brk|Cont].
    + exists R1, m1. split; [exact Hms1|]. split; [exact HRI1|]. split; [exact HK1|]. split; [exact HX1|].
      split; [exact HL1|]. split; [rewrite <- EL4; exact (proj1 (proj2 HIL1)) | exact Hfr1].
    + assert (Hn' : ds_insert s4 = Z.of_nat n) by (subst s4; unfold il_nextA; dsred; lia).
      destruct (IH R1 m1 s4 (str + 1) Hn' HRI1 HK1 HX1 HL1 HIL1 HIV1 ltac:(lia))
        as (R2 & m2 & Hms2 & HRI2 & HK2 & HX2 & HL2 & B12 & Hfr2).
      replace (Z.to_nat (ds_insert s - 1)) with (Z.to_nat (ds_insert s4)) by (rewrite Hn'; lia).
      exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI2|]. split; [exact HK2|]. split; [exact HX2|]. split; [exact HL2|].
      split; [rewrite B12, EL4; reflexivity | FillWinF6aC.fw_chain].
Qed.

(* the loop test's pins: LREGSB's, a2 = lookahead (EVar 41) *)
Definition LPT : list (Z * expr) :=
  [(2, EAdd (EVar 33) (ELit (-320))); (9, EAdd (EVar 32) (ELit 180)); (18, ELit 2147450880);
   (19, EAdd (EVar 32) (ELit 172)); (20, EAdd (EVar 32) (ELit 5932)); (23, EAdd (EVar 32) (ELit 80));
   (24, EAdd (EShr (EAdd (EVar 32) (ELit 96)) 3) (ELit 2147450880));
   (25, EVar 32); (26, EAdd (EVar 32) (ELit 88)); (27, EAdd (EVar 32) (ELit 128));
   (1, EAdd (EShr (EAdd (EVar 32) (ELit 180)) 3) (ELit 2147450880)); (30, EAdd (EVar 32) (ELit 120));
   (31, EAdd (EVar 32) (ELit 112)); (12, EVar 41)].

(* the loop test's reads: the strm field's shadow (through its frame slot), strm, avail_in's shadow, avail_in *)
Definition LTR : list (option expr) :=
  [RVal (EAdd (EShr (EVar 32) 3) (ELit 2147450880)); RVal (ELit 0); RVal (EVar 37); RVal (ELit 0); RVal (EVar 42)].

Local Ltac sz_close :=
  lazymatch goal with
  | |- szwrap 32 ?a mod 2 ^ 64 <> 0 =>
      let E := fresh "E" in intros E; apply (proj1 (szwrap32_u64_zero a ltac:(lia))) in E; lia
  | |- szwrap 32 ?a mod 2 ^ 64 = 0 => apply (proj2 (szwrap32_u64_zero a ltac:(lia))); lia
  | |- context [szwrap 32 ?a mod 2 ^ 64] => rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.szwrap32_u64 a) by lia; destruct (Z.ltb_spec a (2 ^ 31)); lia
  end.

Local Ltac run_lt s dirs :=
  let pins := eval vm_compute in LPT in
  let rdv := eval vm_compute in LTR in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCA 20%nat dirs rdv pins
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 65537); (42%nat, 2 ^ 32)] NoRegions
      [S; sp; W; PV; HD; strm; INP; ws; hs; ds_lookahead s; cs_avail_in (ds_strm s)] NoVals
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.

Local Ltac lt_fin HL :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [unfold FillWin6aA.LREGSA, FillWin6aA.LREGSC; repeat split; reg_goal HR Hfr | fr_weak Hfr]
  end.

(** the loop test: on to the next pass while lookahead < MIN_LOOKAHEAD and avail_in <> 0 *)
(*                   (proof only): one side goal of a run_lt run, by its shape: sz_close first on the szwrap goals;
   fails at once on the main continuation goal; else the old closer list *)
Local Ltac lt_close :=
  lazymatch goal with
  | |- context [mstepsF _ _ _ _] => fail
  | |- context [szwrap 32 _ mod 2 ^ 64] => first [sz_close | fwa_shape | fwaF_close]
  | _ => first [fwa_shape | fwaF_close | sz_close]
  end.

Lemma condA : forall regs m s,
  RI m s -> CSTL s -> LREGSB regs -> getr regs 12 = zw (ds_lookahead s) ->
  0 <= cs_avail_in (ds_strm s) < 2 ^ 32 -> 0 <= ds_lookahead s <= 65536 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x77c)) : word) m s6a_rom)
              (mkst R (if (ds_lookahead s <? MIN_LOOKAHEAD) && negb (cs_avail_in (ds_strm s) =? 0)
                       then ((waddr! (AddrA.f_fill_window + 0x14c)) : word)
                       else ((waddr! (AddrA.f_fill_window + 0x920)) : word)) m s6a_rom)
    /\ LREGSA R /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  intros regs m s HRI HK HL H12 Hai Hlook. open_fw.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  pose proof HUB as UB. destruct UB as [US8 US1 UST1 UST8 UHD2 UPV2 UINP].
  pose proof HL as (P2 & P9 & P18 & P19 & P20 & P23 & P24 & P25 & P26 & P27 & P1 & P30 & P31).
  open_ri HRI.
  lazymatch goal with Hz : zst _ _ _ _ _ _ _ _ _ |- _ =>
    cellS Hz dsl_strm C0; rewrite Z.add_0_r in C0; unfold cell in C0;
    pose proof Hz as (_ & _ & _ & _ & Zs & _);
    pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as Z8; unfold cell in Z8
  end.
  apart 0%nat 1%nat. apart 0%nat 5%nat. apart 1%nat 5%nat.
  clear HROM. fwa_hide.
  unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH. change (258 + 3 + 1) with 262.
  destruct (Z.ltb_spec (ds_lookahead s) 262) as [Ll|Lg]; cbn [andb].
  - destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0) as [A0|A0]; cbn [negb].
    + run_lt s [false; false; false; false].
      (*                   (2) (proof only): run branches one element per sentence, last first (count        5 accesses, 6 stack-region goals, 9 side conditions; 0 = one sentence) *)
      6: fo_acc_pre.
      10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc.
      6: try symexF_acc.
      5: fo_sok_pre.
      10: fo_sok_one. 9: fo_sok_one. 8: fo_sok_one. 7: fo_sok_one.
      6: fo_sok_one. 5: fo_sok_one.
      4: fo_fb. 3: fo_vb. 2: fo_pins.
      1: fo_sc_pre.
      9: symex_cbn; symex_auto. 8: symex_cbn; symex_auto. 7: symex_cbn; symex_auto. 6: symex_cbn; symex_auto.
      5: symex_cbn; symex_auto. 4: symex_cbn; symex_auto. 3: symex_cbn; symex_auto. 2: symex_cbn; symex_auto.
      1: symex_cbn; symex_auto.
      (*                   (proof only): the closer sweep one sentence per goal, last first (9 goals, the main goal included); the old sweep after them *)
      9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [lt_close] end.
      8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [lt_close] end.
      7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [lt_close] end.
      6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [lt_close] end.
      5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [lt_close] end.
      4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [lt_close] end.
      3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [lt_close] end.
      2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [lt_close] end.
      1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [lt_close] end.
      all: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [lt_close] end.   (*                    the closer sweep skips the main continuation goal (proof only) *)
      fwa_unhide. lt_fin HL.
    + run_lt s [false; false; false; true].
      (*                   (2) (proof only): run branches one element per sentence, last first (count        5 accesses, 6 stack-region goals, 9 side conditions; 0 = one sentence) *)
      6: fo_acc_pre.
      10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc.
      6: try symexF_acc.
      5: fo_sok_pre.
      10: fo_sok_one. 9: fo_sok_one. 8: fo_sok_one. 7: fo_sok_one.
      6: fo_sok_one. 5: fo_sok_one.
      4: fo_fb. 3: fo_vb. 2: fo_pins.
      1: fo_sc_pre.
      9: symex_cbn; symex_auto. 8: symex_cbn; symex_auto. 7: symex_cbn; symex_auto. 6: symex_cbn; symex_auto.
      5: symex_cbn; symex_auto. 4: symex_cbn; symex_auto. 3: symex_cbn; symex_auto. 2: symex_cbn; symex_auto.
      1: symex_cbn; symex_auto.
      (*                   (proof only): the closer sweep one sentence per goal, last first (9 goals, the main goal included); the old sweep after them *)
      9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [lt_close] end.
      8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [lt_close] end.
      7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [lt_close] end.
      6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [lt_close] end.
      5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [lt_close] end.
      4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [lt_close] end.
      3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [lt_close] end.
      2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [lt_close] end.
      1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [lt_close] end.
      all: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [lt_close] end.   (*                    the closer sweep skips the main continuation goal (proof only) *)
      fwa_unhide. lt_fin HL.
  - run_lt s [true].
    (*                   (2) (proof only): run branches one element per sentence, last first (count        0 accesses, 0 stack-region goals, 0 side conditions; 0 = one sentence) *)
    6: fo_acc.
    5: fo_sok.
    4: fo_fb. 3: fo_vb. 2: fo_pins.
    1: fo_sc.
    (*                   (proof only): the closer sweep one sentence per goal, last first (5 goals, the main goal included); the old sweep after them *)
    5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [lt_close] end.
    4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [lt_close] end.
    3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [lt_close] end.
    2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [lt_close] end.
    1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [lt_close] end.
    all: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [lt_close] end.   (*                    the closer sweep skips the main continuation goal (proof only) *)
    fwa_unhide. lt_fin HL.
Qed.

End Walk.
End FXG.
