(*                          (            ,        row 33): r2 port of         D17b/D6A/FillWinF6aD.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FillWinF6aD. *)
(*                            's D6A/FillWinF6aD replayed in the footprint form (D6A/FillWinF6aK: FWF, symexF, mstepsF); the rest of this text is        's. *)
(*         (ASan deflate side,           ): fill_window on the dsl ASan image, the rest of the loop body (the twin of
   D6U/FillWin6uC): lookahead += n (f + 0x514), then either straight to the loop test (f + 0x758) or, with
   lookahead + insert >= 3, ins_h from window[str] and window[str + 1] and the insert loop (f + 0x620, each pass
   shadow-checked); the loop test (back to f + 0x144, or out to f + 0x8ec). *)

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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DKBase6a ShadowE1 ShadowSym RtCellsA Callee6a DeflKitA6a FillWin6aA FillWinF6aC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt Ck6aProof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a CalleeFk6a FillWinF6aK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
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
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis HINP : 0 < zp_in zp \/ arr_len (cs_input (ds_strm ds)) = 0.

Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation LF := (FillWin6aA.LF S sp p ds).
Hypothesis HLFimg : forall x, in_franges LF x -> IMG6A_LO <= x < IMG6A_HI -> False.
Local Abbreviation RI := (FillWin6aA.RI mem S sp p zp ds ra regs0 ROM).
Local Abbreviation CSTL := (FillWin6aA.CSTL ds).
Local Abbreviation LREGSA := (FillWin6aA.LREGSA S sp).
Local Abbreviation LREGSC := (FillWin6aA.LREGSC S sp).
Local Abbreviation FWX := (FillWin6aA.FWX S sp).
Local Abbreviation SHW_RI := (FillWin6aA.SHW_RI mem S sp p zp ds ra regs0 ROM HFW HSHW HAM HLFimg).
Local Abbreviation RI_updZ := (FillWin6aA.RI_updZ mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation FWX_write_other := (FillWin6aA.FWX_write_other mem S sp p zp ds HFW).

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

Local Abbreviation LREGSN := (FillWinF6aC.LREGSN S sp).
Local Abbreviation RI_lookahead := (FillWin6aA.RI_lookahead mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_ins_h := (FillWin6aA.RI_ins_h mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).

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

(** the loop's registers with s5 free: LREGSA's but x21 *)
Definition LREGSB (R : bvmap 5 word) : Prop :=
  getr R 2 = zw (sp + -320) /\ getr R 9 = zw (S + 180)
  /\ getr R 18 = zw 2147450880 /\ getr R 19 = zw (S + 172) /\ getr R 20 = zw (S + 5932)
  /\ getr R 23 = zw (S + 80) /\ getr R 24 = zw ((S + 96) / 2 ^ 3 + 2147450880)
  /\ getr R 25 = zw S /\ getr R 26 = zw (S + 88) /\ getr R 27 = zw (S + 128)
  /\ getr R 1 = zw ((S + 180) / 2 ^ 3 + 2147450880) /\ getr R 30 = zw (S + 120) /\ getr R 31 = zw (S + 112).

(* the pins at f + 0x514: LREGSN with s8 = n (EVar 41) *)
Definition LPN : list (Z * expr) :=
  [(2, EAdd (EVar 33) (ELit (-320))); (9, EAdd (EVar 32) (ELit 180)); (18, ELit 2147450880);
   (19, EAdd (EVar 32) (ELit 172)); (20, EAdd (EVar 32) (ELit 5932)); (23, EAdd (EVar 32) (ELit 80)); (24, EVar 41);
   (25, EVar 32); (26, EAdd (EVar 32) (ELit 88)); (27, EAdd (EVar 32) (ELit 128));
   (1, EAdd (EShr (EAdd (EVar 32) (ELit 180)) 3) (ELit 2147450880)); (30, EAdd (EVar 32) (ELit 120));
   (31, EAdd (EVar 32) (ELit 112))].

(* lookahead += n: the reads up to the insert test *)
Definition LKR0 : list (option expr) :=
  [RVal (ELit 0); RVal (EVar 42); RVal (EShr (EAdd (EVar 32) (ELit 5932)) 3); RVal (ELit 0);
   RVal (EShr (EAdd (EVar 32) (ELit 120)) 3); RVal (EShr (EAdd (EVar 32) (ELit 112)) 3); RVal (EVar 43);
   RVal (EAdd (EShr (EAdd (EVar 32) (ELit 96)) 3) (ELit 2147450880))].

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
Local Ltac run_lk s n dirs rds :=
  let pins := eval vm_compute in LPN in
  let rdv := eval vm_compute in rds in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCA 80%nat dirs rdv pins
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 65537); (42%nat, 65537); (43%nat, 65537);
       (44%nat, 65537); (45%nat, 32); (46%nat, 65536)] NoRegions
      [S; sp; W; PV; HD; strm; INP; ws; hs; n; ds_lookahead s; ds_insert s; ds_strstart s; ds_hash_shift s;
       ds_hash_mask s] NoVals
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.

Local Ltac open_lk m s HRI HW HK HL :=
  open_fw; open_wf HW;
  let Kwl := fresh "Kwl" in let Kpl := fresh "Kpl" in let Khl := fresh "Khl" in let Kin := fresh "Kin" in
  let Kwr := fresh "Kwr" in let Kws := fresh "Kws" in let Khs := fresh "Khs" in
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs);
  let AMB := fresh "AMB" in pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB;
  let UB := fresh "UB" in pose proof HUB as UB;
  destruct UB as [US8 US1 UST1 UST8 UHD2 UPV2 UINP];
  pose proof HL as (P2 & P9 & P18 & P19 & P20 & P23 & P24 & P25 & P26 & P27 & P1 & P30 & P31);
  open_ri HRI;
  lazymatch goal with Hz : zst _ _ _ _ _ _ _ _ _ |- _ =>
    let C180 := fresh "C180" in let C5932 := fresh "C5932" in let C172 := fresh "C172" in let C96 := fresh "C96" in
    let C144 := fresh "C144" in let C140 := fresh "C140" in let C128 := fresh "C128" in
    cellS Hz dsl_lookahead C180; cellS Hz dsl_insert C5932; cellS Hz dsl_strstart C172; cellS Hz dsl_window C96;
    cellS Hz dsl_hash_shift C144; cellS Hz dsl_hash_mask C140; cellS Hz dsl_ins_h C128;
    unfold cell in C180, C5932, C172, C96, C144, C140, C128;
    let Hwin := fresh "Hwin" in pose proof Hz as (_ & Hwin & _); unfold dsl_windowA in Hwin; rewrite Kwl in Hwin;
    let Hcw := fresh "Hcw" in
    assert (Hcw : cells s6a_segs m W 1 1 (2 * ws) (wb (ds_window s)));
    [ refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hwin); intros i Hi; symmetry; apply wb_get; [|rewrite Kwl; exact Hi];
      intros j Hj; apply (wf_wb _ _ _ HW); rewrite <- Kwl; exact Hj | ]
  end;
  apart 0%nat 1%nat; apart 0%nat 2%nat; apart 1%nat 2%nat.

(** lookahead += n; lookahead + insert < 3: on to the loop test *)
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
Lemma shWS_out : forall y k, 0 <= y < 2 * ds_w_size ds -> 0 <= k ->
  (p_window p + y) / 2 ^ 3 + 2147450881 <= S + k \/ S + 5936 <= (p_window p + y) / 2 ^ 3 + 2147450880.
Proof.
  intros y k Hy Hk. pose proof HAM as (A1 & A2 & _).
  pose proof (wf_wsr _ _ _ (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW)) as Lws.
  unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in A1, A2.
  destruct A1 as [[L1 L2] | [L1 L2]]; [right | left]; destruct A2 as [[M1 M2] | [M1 M2]];
    Z.div_mod_to_equations; lia.
Qed.
(*                   (proof only,       z81): the copy walk's slow side-goal shapes, each proved once: stack / state
   and window / state apart (fw_pre's regions 0 stack, 1 state, 2 window), the window shadow's top (HAM's window
   band), the window shadow reads 0 (sh0_rd over the window's shz0 fact) *)
Lemma stkS_out : forall a b c d, -4416 <= a -> b <= 0 -> 0 <= c -> d <= 5968 ->
  sp + b <= S + c \/ S + d <= sp + a.
Proof. intros a b c d Ha Hb Hc Hd. apart 0%nat 1%nat. unfold FW_STK in *. lia. Qed.
Lemma winS_out : forall y a b, 0 <= y < 2 * ds_w_size ds -> 0 <= a -> b <= 5968 ->
  p_window p + y + 1 <= S + a \/ S + b <= p_window p + y.
Proof. intros y a b Hy Ha Hb. apart 1%nat 2%nat. lia. Qed.
Lemma shW_top : forall y, 0 <= y < 2 * ds_w_size ds -> (p_window p + y) / 2 ^ 3 + 2147450881 <= 2 ^ 64.
Proof.
  intros y Hy. pose proof HAM as (_ & A2 & _).
  pose proof (wf_wsr _ _ _ (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW)) as Lws.
  unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in A2.
  destruct A2 as [[M1 M2] | [M1 M2]]; Z.div_mod_to_equations; lia.
Qed.
Lemma shW_rd0 : forall M y, shz0 s6a_segs M (p_window p) (2 * ds_w_size ds) -> 0 <= y < 2 * ds_w_size ds ->
  exists bs, rdn s6a_segs M (zw ((p_window p + y) / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0.
Proof.
  intros M y H Hy. pose proof HAM as (_ & A2 & _).
  pose proof (wf_wsr _ _ _ (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW)) as Lws.
  unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in A2.
  apply (sh0_rd s6a_segs M (p_window p) (2 * ds_w_size ds) (p_window p + y) H);
    destruct A2 as [[M1 M2] | [M1 M2]]; lia.
Qed.
Local Ltac fwa_shape :=
  lazymatch goal with
  | |- (p_window p + ?x) / 2 ^ 3 + 2147450881 <= S + ?k \/ S + 5936 <= (p_window p + ?x) / 2 ^ 3 + 2147450880 =>
      apply (shWS_out x k); [split; [first [apply Z.mod_pos_bound; lia | lia] | first [rewrite Z.mod_small by lia; lia | lia]] | lia]
  | |- (S + ?c) / 2 ^ 3 + 2147450881 <= S + ?k \/ S + 5936 <= (S + ?c) / 2 ^ 3 + 2147450880 =>
      apply (shS_outk c k); lia
  | |- (S + ?c) / 2 ^ 3 + 2147450881 <= 2 ^ 64 => apply (shS_top c); lia
  | |- (p_window p + ?x) / 2 ^ 3 + 2147450881 <= 2 ^ 64 =>
      apply (shW_top x); split; [first [apply Z.mod_pos_bound; lia | lia] | first [rewrite Z.mod_small by lia; lia | lia]]
  | |- p_window p + ?x + 1 <= S + ?a \/ S + ?b <= p_window p + ?x =>
      apply (winS_out x a b); [split; [first [apply Z.mod_pos_bound; lia | lia] | first [rewrite Z.mod_small by lia; lia | lia]] | lia | lia]
  | |- sp + ?b <= S + ?c \/ S + ?d <= sp + ?a => apply (stkS_out a b c d); lia
  end.
Local Ltac shW_rd :=
  lazymatch goal with
  | |- exists bs, rdn s6a_segs ?m (zw ((p_window p + ?y) / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0 =>
      match goal with H : shz0 s6a_segs m (p_window p) (2 * ds_w_size ds) |- _ =>
        apply (shW_rd0 m y H); split; [first [apply Z.mod_pos_bound; lia | lia] | first [rewrite Z.mod_small by lia; lia | lia]]
      end
  end.
(*                   (proof only): lia without the context's disjunctions first (the finisher runs after fwa_unhide) *)
Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end; lia) | lia ].
(*                   (proof only): one side goal of a run, by its shape; fails at once on the main continuation goal *)
Local Ltac lk_close :=
  lazymatch goal with
  | |- context [mstepsF _ _ _ _] => fail
  | |- exists bs, rdn _ _ (zw ((p_window p + _) / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0 => shW_rd
  | |- exists bs, rdn _ _ (zw (p_window p + _)) _ = Some bs /\ bytes_le_to_Z bs = fam _ _ _ _ _ _ =>
      cbn [fam]; rewrite Z.mod_small by lia; cells_rd
  | |- exists bs, rdn _ _ (zw (sp + _)) _ = Some bs /\ _ => first [symex_read_auto | fwaF_close]
  | _ => first [fwa_shape | fwaF_close]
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

Lemma lk_smallA : forall regs m s n,
  RI m s -> fw_wf ws hs s -> FillWin6aA.CSTL ds s -> FWX m -> LREGSN regs n -> 0 <= n ->
  ds_lookahead s + n <= 2 * ws - ds_strstart s ->
  ds_lookahead s + n + ds_insert s < 3 ->
  let s' := set_lookahead s (ds_lookahead s + n) in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x538)) : word) m s6a_rom)
                 (mkst R ((waddr! (AddrA.f_fill_window + 0x77c)) : word) m' s6a_rom)
    /\ RI m' s' /\ FillWin6aA.CSTL ds s' /\ FWX m' /\ LREGSB R /\ getr R 12 = zw (ds_lookahead s + n)
    /\ (forall r : reg, reg_in r fwk = false -> getr R r = getr regs r).
Proof.
  intros regs m s n HRI HW HK HX HL Hn Hln Hsm s'. open_lk m s HRI HW HK HL. open_fwx HX.
  clear HROM. fwa_hide.
  run_lk s n [false; false; true] LKR0.
  6: fo_acc. 5: fo_sok. 4: fo_fb. 3: fo_vb. 2: fo_pins. 1: fo_sc.
  (*                   (proof only): one sentence per side goal, last first (      z82: 12 side goals, the main goal last) *)
  12: try solve [lk_close]. 11: try solve [lk_close]. 10: try solve [lk_close]. 9: try solve [lk_close].
  8: try solve [lk_close]. 7: try solve [lk_close]. 6: try solve [lk_close]. 5: try solve [lk_close].
  4: try solve [lk_close]. 3: try solve [lk_close]. 2: try solve [lk_close]. 1: try solve [lk_close].
  all: try solve [lk_close].   (*                    the closer sweep by goal shape; lk_close fails at once on the main continuation goal (proof only) *)
  fwa_unhide.
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    try lazymatch type of Hms with context [Z_to_le_bytes 4 (szwrap 32 ?e)] =>
      rewrite (szwrap32_small e) in Hms by lia; replace e with (ds_lookahead s + n) in Hms by lia end;
    eexists R, _; split; [exact Hms|];
    split; [apply RI_lookahead; [exact HRI | exact HK]|];
    split; [apply FillWin6aA.CSTL_lookahead; exact HK|];
    split; [apply FWX_write_other; [exact HX | lia | rewrite ?length_Z_to_le_bytes; lia | rewrite ?length_Z_to_le_bytes; lia]|];
    split;
    [ unfold LREGSB; repeat split;
      first [ regkeep Hfr; assumption
            | let Ax := fresh "Ax" in lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as Ax end;
              rewrite Ax; rewrite ?szwrap32_small by lia; first [reflexivity | f_equal; lia] ]
    | split;
      [ let Ax := fresh "Ax" in symex_reg HR (12%bv : reg) as Ax; rewrite Ax; rewrite ?szwrap32_small by lia;
        first [reflexivity | f_equal; lia]
      | fr_weak Hfr ] ]
  end.
Qed.

(** the insert loop's registers at its head (f + 0x620): t1 = insert, a2 = lookahead, a5 = str, a7 = hash_shift,
    a4 = window, t0 = hash_mask, a3 / a6 the shadow of insert / ins_h, s0 = 2, s5 / s6 head's / prev's field shadow
    offsets *)
Definition ILREGSA (R : bvmap 5 word) (s : deflate_state) (str : Z) : Prop :=
  getr R 6 = zw (ds_insert s) /\ getr R 12 = zw (ds_lookahead s) /\ getr R 15 = zw str
  /\ getr R 17 = zw (ds_hash_shift s) /\ getr R 14 = zw W /\ getr R 5 = zw (ds_hash_mask s)
  /\ getr R 13 = zw ((S + 5932) / 2 ^ 3 + 2147450880) /\ getr R 16 = zw ((S + 128) / 2 ^ 3 + 2147450880)
  /\ getr R 8 = zw 2 /\ getr R 21 = zw ((S + 120) / 2 ^ 3) /\ getr R 22 = zw ((S + 112) / 2 ^ 3).

Definition LKR1 : list (option expr) :=
  LKR0 ++ [RVal (EAdd (EShr (EAdd (EVar 32) (ELit 172)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (ELit 0);
           RVal (EVar 44); RVal (EAdd (EVar 32) (ELit 96)); RVal (EVar 34); RVal (ELit 0);
           RVal (EAdd (EVar 32) (ELit 144)); RVal (EAdd (EVar 32) (ELit 140)); RVal (ELit 0);
           RVal (EApp1 0%nat (ESub (EVar 44) (EVar 43))); RVal (ELit 0); RVal (ELit 0); RVal (EVar 45); RVal (ELit 0);
           RVal (EApp1 0%nat (EAdd (ESub (EVar 44) (EVar 43)) (ELit 1))); RVal (EVar 46)].

(** lookahead += n; lookahead + insert >= 3: ins_h from window[str] and window[str + 1] (str = strstart - insert),
    to the insert loop's head *)
Lemma lk_bigA : forall regs m s n,
  RI m s -> fw_wf ws hs s -> FillWin6aA.CSTL ds s -> FWX m -> LREGSN regs n -> 0 <= n ->
  ds_lookahead s + n <= 2 * ws - ds_strstart s ->
  3 <= ds_lookahead s + n + ds_insert s ->
  let str := ds_strstart s - ds_insert s in
  let s1 := set_lookahead s (ds_lookahead s + n) in
  let s2 := set_ins_h s1 (arr_get (ds_window s) str) in
  let s3 := set_ins_h s2 (update_hash s2 (ds_ins_h s2) (arr_get (ds_window s) (str + 1))) in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x538)) : word) m s6a_rom)
                 (mkst R ((waddr! (AddrA.f_fill_window + 0x644)) : word) m' s6a_rom)
    /\ RI m' s3 /\ FillWin6aA.CSTL ds s3 /\ FWX m' /\ LREGSB R /\ ILREGSA R s3 str
    /\ (forall r : reg, reg_in r fwk = false -> getr R r = getr regs r).
Proof.
  intros regs m s n HRI HW HK HX HL Hn Hln Hbig str s1 s2 s3. open_lk m s HRI HW HK HL. open_fwx HX.
  clear HROM. fwa_hide.
  run_lk s n [false; false; false; false; false; false; false; false; false; false; false] LKR1.
  (*                   (2) (proof only): the access and side-condition branches one element per sentence, last first (count        30 accesses, 47 side conditions) *)
  6: fo_acc_pre.
  35: try symexF_acc. 34: try symexF_acc. 33: try symexF_acc. 32: try symexF_acc.
  31: try symexF_acc. 30: try symexF_acc. 29: try symexF_acc. 28: try symexF_acc.
  27: try symexF_acc. 26: try symexF_acc. 25: try symexF_acc. 24: try symexF_acc.
  23: try symexF_acc. 22: try symexF_acc. 21: try symexF_acc. 20: try symexF_acc.
  19: try symexF_acc. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc.
  15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc.
  11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc.
  7: try symexF_acc. 6: try symexF_acc.
  5: fo_sok. 4: fo_fb. 3: fo_vb. 2: fo_pins.
  1: fo_sc_pre.
  47: symex_cbn; symex_auto. 46: symex_cbn; symex_auto. 45: symex_cbn; symex_auto. 44: symex_cbn; symex_auto.
  43: symex_cbn; symex_auto. 42: symex_cbn; symex_auto. 41: symex_cbn; symex_auto. 40: symex_cbn; symex_auto.
  39: symex_cbn; symex_auto. 38: symex_cbn; symex_auto. 37: symex_cbn; symex_auto. 36: symex_cbn; symex_auto.
  35: symex_cbn; symex_auto. 34: symex_cbn; symex_auto. 33: symex_cbn; symex_auto. 32: symex_cbn; symex_auto.
  31: symex_cbn; symex_auto. 30: symex_cbn; symex_auto. 29: symex_cbn; symex_auto. 28: symex_cbn; symex_auto.
  27: symex_cbn; symex_auto. 26: symex_cbn; symex_auto. 25: symex_cbn; symex_auto. 24: symex_cbn; symex_auto.
  23: symex_cbn; symex_auto. 22: symex_cbn; symex_auto. 21: symex_cbn; symex_auto. 20: symex_cbn; symex_auto.
  19: symex_cbn; symex_auto. 18: symex_cbn; symex_auto. 17: symex_cbn; symex_auto. 16: symex_cbn; symex_auto.
  15: symex_cbn; symex_auto. 14: symex_cbn; symex_auto. 13: symex_cbn; symex_auto. 12: symex_cbn; symex_auto.
  11: symex_cbn; symex_auto. 10: symex_cbn; symex_auto. 9: symex_cbn; symex_auto. 8: symex_cbn; symex_auto.
  7: symex_cbn; symex_auto. 6: symex_cbn; symex_auto. 5: symex_cbn; symex_auto. 4: symex_cbn; symex_auto.
  3: symex_cbn; symex_auto. 2: symex_cbn; symex_auto. 1: symex_cbn; symex_auto.
  (*                   (proof only): one sentence per side goal, last first (      z82: 35 side goals, the main goal last) *)
  35: try solve [lk_close]. 34: try solve [lk_close]. 33: try solve [lk_close]. 32: try solve [lk_close].
  31: try solve [lk_close]. 30: try solve [lk_close]. 29: try solve [lk_close]. 28: try solve [lk_close].
  27: try solve [lk_close]. 26: try solve [lk_close]. 25: try solve [lk_close]. 24: try solve [lk_close].
  23: try solve [lk_close]. 22: try solve [lk_close]. 21: try solve [lk_close]. 20: try solve [lk_close].
  19: try solve [lk_close]. 18: try solve [lk_close]. 17: try solve [lk_close]. 16: try solve [lk_close].
  15: try solve [lk_close]. 14: try solve [lk_close]. 13: try solve [lk_close]. 12: try solve [lk_close].
  11: try solve [lk_close]. 10: try solve [lk_close]. 9: try solve [lk_close]. 8: try solve [lk_close].
  7: try solve [lk_close]. 6: try solve [lk_close]. 5: try solve [lk_close]. 4: try solve [lk_close].
  3: try solve [lk_close]. 2: try solve [lk_close]. 1: try solve [lk_close].
  all: try solve [lk_close].   (*                    the closer sweep by goal shape; lk_close fails at once on the main continuation goal (proof only) *)
  fwa_unhide.
  (*                   (proof only): the finisher one step per sentence *)
  lazymatch goal with Hms : mstepsF _ _ _ (mkst _ _ _ _) |- _ =>
    change (ds_strstart s - ds_insert s) with str in Hms; cbn [fam] in Hms end.
  lazymatch goal with Hms : mstepsF _ _ _ (mkst _ _ _ _) |- _ =>
    rewrite !(wb_get (ds_window s) ltac:(intros j Hj; apply (wf_wb _ _ _ HW); rewrite <- Kwl; exact Hj)) in Hms
      by (rewrite Kwl; lia_nd) end.
  lazymatch goal with Hms : mstepsF _ _ _ (mkst _ _ _ _) |- _ =>
    rewrite (update_hash_sllw s2 (arr_get (ds_window s) str) (ds_hash_shift s) (arr_get (ds_window s) (str + 1))
               (ds_hash_mask s)) in Hms by (subst s2 s1; dsred; try reflexivity; lia_nd) end.
  lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ => eexists R, _; split; [exact Hms|]; clear Hms end.
  subst s3 s2 s1 str.
  split.
  { apply RI_ins_h;
      [ apply RI_ins_h; [apply RI_lookahead; [exact HRI | exact HK] | apply FillWin6aA.CSTL_lookahead; exact HK]
      | apply FillWin6aA.CSTL_ins_h, FillWin6aA.CSTL_lookahead; exact HK ]. }
  split. { apply FillWin6aA.CSTL_ins_h, FillWin6aA.CSTL_ins_h, FillWin6aA.CSTL_lookahead; exact HK. }
  split.
  { repeat (apply FWX_write_other; [| lia | rewrite ?length_Z_to_le_bytes; lia | rewrite ?length_Z_to_le_bytes; lia]).
    exact HX. }
  split; [unfold LREGSB | unfold ILREGSA; dsred].
  all: repeat split.
  all: lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _ |- _ =>
    first [ regkeep Hfr; assumption
          | let Ax := fresh "Ax" in lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as Ax end;
            rewrite Ax; rewrite ?szwrap32_small by lia_nd; first [reflexivity | f_equal; lia_nd]
          | fr_weak Hfr ] end.
Qed.

End Walk.
End FXG.

