(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                               1 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(*                            's D6A/FillWinF6aP replayed in the footprint form (D6A/FillWinF6aK: FWF, symexF, mstepsF); the rest of this text is        's. *)
(*         (ASan deflate side,           ): fill_window on the dsl ASan image, the prologue (f .. f + 0x144, the loop
   head): the 13 saved registers, the shadow base through its .got slot, the w_size check, and the 20 frame slots the
   loop reads back. Over D6A/FillWin6aA's frame of reference. *)
(* BOTH twin (                       ,           's piece                             ; from the ASan text above,
   F/lead/tree D6A/FillWinF6aP.v         ): the prologue of the both fill_window (f_fill_window+0x0 .. f + 0x14c, the loop head),
   over Both/D6A/FillWin6aA and Both/D6A/FillWinF6aK. Read on both-patched.dis e786d02d (path
                                     two branches, both decided by the run; four first reads):
   - the frame is 288 bytes (FillWin6aA.FW_FRAME): the agree list (sp - 288, 288) and the frame bound 288;
   - the .got slot of the shadow base (A_SHGOT) reads A_SHVAR (ShadowA's names; the 11-15 values are not kept here);
   - the loop head's registers are both's (FillWin6aA.LREGSA); pro_clob is the run's own changed list. *)

(* RETARGET (            ,     hand retarget,                     ): the 11-15 DECIMAL image values in code, which retarget_r5 does not rewrite, named by hand: R3 x1, R4 x3. R1 = the image range as AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo); R2 = the image's shadow as shadow_of img_lo .. shadow_of img_hi (the placed AU FillWinF6aK.fwf_facts form); R3 = ShadowA.A_SHGOT's AddrAU name; R4 = ShadowA.A_SHVAR's AddrAU name. No 11-15 address literal is left in comments: listing addresses are written function + offset (                      ). *)
(*     SPEED (            , proof only;                    ): keep_arith before the whole-context lia (fwa_lia override, 0 closer(s)); the 11-15 tactics stay the fallback. Statements unchanged. *)
(*     SPEED (            , proof only;                    ): the ASan twin's open form of symexF (             's     (2) method, as           carried it to FillWinF6aB / C / D) with each run's side assertions one element per sentence (AU counts from       prb1: K 40 J 40 S 9) and the closer sweeps skipping the walk goal. Statements unchanged. *)
(*     SPEED (            , proof only;                ): pro_runA's closer sweep one goal per sentence first, and its Hag / Hgr sentence in parts, after the placed ASan twin FillWinF6aP's     edition (             ). Statements unchanged. *)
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
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWin6aA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWinF6aK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   (*               #[local], the     's        zify-flag        *)
Unset Lia Cache. Unset Nia Cache.
(*     speed (            , proof only): the ASan twin's open form of symexF, word for word *)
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
(*     speed (            , proof only;                    ): keep only the Z-arithmetic facts before a whole-context
   lia / Z.div_mod_to_equations (           's     form in the ASan r2 twins); the 11-15 tactics stay the fallback *)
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
Local Ltac symexF_acc_hook0 ::= fwf_hook.

(* BOTH: the granule offset the prologue stores, as symex writes it *)
Lemma fwp_land7 : forall x : Z, Z.land x 7 = x mod 2 ^ 3.
Proof. intros x. change 7 with (Z.ones 3). apply Z.land_ones. lia. Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.
Variable ROM : (word -> option byte) -> Prop.
Variable RNG : footprint.
Hypothesis Hret : ret_ok ra.
Hypothesis HFW : fw_pre s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc FW_STK mem S sp p zp ds.
Hypothesis HF : FWF RNG S sp p zp ds.
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6a ROM.
Hypothesis HUB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.ub_pre S p zp.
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

Local Ltac open_fw := open_fwpre HFW;
  unfold FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK in *.
Local Ltac apart i j := apart_of HFW i j.

Definition pro_clob : list reg := [1; 2; 5; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 19; 23; 24; 25; 26; 27]%bv.

Lemma pro_runA :
  getr regs0 1 = ra -> getr regs0 2 = zw sp -> getr regs0 10 = zw S ->
  exists R m1, mstepsF s6a_segs RNG (mkst regs0 ((waddr! AddrAU.f_fill_window) : word) mem s6a_rom)
                 (mkst R ((waddr! (AddrAU.f_fill_window + 0x14c)) : word) m1 s6a_rom)
    /\ RI m1 ds /\ CSTL ds /\ LREGSA R
    /\ (forall r : reg, reg_in r pro_clob = false -> getr R r = getr regs0 r).
Proof using HAM HD2 HF HFW HLFimg HROM HSHW HUB PV2 ROM_local.
  intros H1 H2 H10. open_fw. pose proof (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW) as HW. open_wf HW.
  pose proof HUB as HUB'. destruct HUB' as [US8 US1 UST1 UST8 UHD2 UPV2 UINP].
  pose proof (fp_zst _ _ _ _ _ _ _ _ _ _ _ HFW) as Hz.
  pose proof (fp_map _ _ _ _ _ _ _ _ _ _ _ HFW) as MF. unfold mapped in MF.
  cellS Hz dsl_w_size C80. unfold cell in C80.
  pose proof HSHW as (RTC & _ & SSS & _). pose proof (proj1 RTC) as SB. unfold dsl_SIZE in SSS.
  destruct (shbase_cells s6a_segs _ SB) as (G1 & G2). unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  assert (G1' : rdn s6a_segs mem (zw (0 + AddrAU.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 AddrAU.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs mem (zw (0 + AddrAU.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  apart 0%nat 1%nat. apart 0%nat 2%nat. apart 0%nat 3%nat. apart 0%nat 4%nat. apart 0%nat 5%nat. apart 0%nat 6%nat.
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  pose proof (u64_range ra) as U1.
  pose proof (u64_range (getr regs0 8)) as U8. pose proof (u64_range (getr regs0 9)) as U9.
  pose proof (u64_range (getr regs0 18)) as U18. pose proof (u64_range (getr regs0 19)) as U19.
  pose proof (u64_range (getr regs0 20)) as U20. pose proof (u64_range (getr regs0 21)) as U21.
  pose proof (u64_range (getr regs0 22)) as U22. pose proof (u64_range (getr regs0 23)) as U23.
  pose proof (u64_range (getr regs0 24)) as U24. pose proof (u64_range (getr regs0 25)) as U25.
  pose proof (u64_range (getr regs0 26)) as U26. pose proof (u64_range (getr regs0 27)) as U27.
  pose proof HROM as HROM0. clear HROM. fwa_hide.
  Time fwf_ensure HF HFW; symexF_open s6a_segs fwCA 100%nat [false; false]
    [RVal (ELit AddrAU.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 35)]
    [(1, EVar 33); (2, EVar 34); (10, EVar 32)]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 64); (34%nat, 2 ^ 64); (35%nat, 32769)] NoRegions
    [S; bv_unsigned ra; sp; ws] NoVals (fam (ds_window ds) (ds_head ds) (ds_prev ds) (cs_input (ds_strm ds))) F0'
    RNG (mkst regs0 ((waddr! AddrAU.f_fill_window) : word) mem s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end.
  (*     (proof only): the run's six side assertions one element per sentence, last first (      prb1: 40 accesses, 40 sok goals, 9 side conditions) *)
  6: fo_acc_pre.
  45: try symexF_acc. 44: try symexF_acc. 43: try symexF_acc. 42: try symexF_acc.
  41: try symexF_acc. 40: try symexF_acc. 39: try symexF_acc. 38: try symexF_acc.
  37: try symexF_acc. 36: try symexF_acc. 35: try symexF_acc. 34: try symexF_acc.
  33: try symexF_acc. 32: try symexF_acc. 31: try symexF_acc. 30: try symexF_acc.
  29: try symexF_acc. 28: try symexF_acc. 27: try symexF_acc. 26: try symexF_acc.
  25: try symexF_acc. 24: try symexF_acc. 23: try symexF_acc. 22: try symexF_acc.
  21: try symexF_acc. 20: try symexF_acc. 19: try symexF_acc. 18: try symexF_acc.
  17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc.
  13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc.
  9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc.
  5: fo_sok_pre.
  44: fo_sok_one. 43: fo_sok_one. 42: fo_sok_one. 41: fo_sok_one.
  40: fo_sok_one. 39: fo_sok_one. 38: fo_sok_one. 37: fo_sok_one.
  36: fo_sok_one. 35: fo_sok_one. 34: fo_sok_one. 33: fo_sok_one.
  32: fo_sok_one. 31: fo_sok_one. 30: fo_sok_one. 29: fo_sok_one.
  28: fo_sok_one. 27: fo_sok_one. 26: fo_sok_one. 25: fo_sok_one.
  24: fo_sok_one. 23: fo_sok_one. 22: fo_sok_one. 21: fo_sok_one.
  20: fo_sok_one. 19: fo_sok_one. 18: fo_sok_one. 17: fo_sok_one.
  16: fo_sok_one. 15: fo_sok_one. 14: fo_sok_one. 13: fo_sok_one.
  12: fo_sok_one. 11: fo_sok_one. 10: fo_sok_one. 9: fo_sok_one.
  8: fo_sok_one. 7: fo_sok_one. 6: fo_sok_one. 5: fo_sok_one.
  4: fo_fb. 3: fo_vb. 2: fo_pins.
  1: fo_sc_pre.
  9: symex_cbn; symex_auto. 8: symex_cbn; symex_auto. 7: symex_cbn; symex_auto. 6: symex_cbn; symex_auto.
  5: symex_cbn; symex_auto. 4: symex_cbn; symex_auto. 3: symex_cbn; symex_auto. 2: symex_cbn; symex_auto.
  1: symex_cbn; symex_auto.
  Time all: try solve [rewrite H1; rewrite zw_u; reflexivity].
  (*     (proof only): the closer sweep one goal per sentence first (the main goal is the last goal; each `1:` closes one side goal or meets the main goal); the old sweep after them as the net *)
  1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close] end.
  1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close] end.
  1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close] end.
  1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close] end.
  1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close] end.
  1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close] end.
  1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close] end.
  1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close] end.
  1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close] end.
  1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close] end.
  1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close] end.
  1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close] end.
  Time all: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close] end.
  fwa_unhide.
  eexists R, _. split; [exact Hms|].
  (*     (proof only): the Hag / Hgr sentence in parts, the ASan twin's form; `do 4 try` then the original repeat *)
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?m1 _) =>
  assert (Hag : agree_out [(sp - 288, 288)] mem m1) end.
  { do 4 try (apply agree_out_wbytes; [ | lia | rewrite length_Z_to_le_bytes; lia | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    do 4 try (apply agree_out_wbytes; [ | lia | rewrite length_Z_to_le_bytes; lia | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    do 4 try (apply agree_out_wbytes; [ | lia | rewrite length_Z_to_le_bytes; lia | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    do 4 try (apply agree_out_wbytes; [ | lia | rewrite length_Z_to_le_bytes; lia | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    repeat (apply agree_out_wbytes; [ | lia | rewrite length_Z_to_le_bytes; lia | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    apply agree_out_refl. }
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?m1 _) =>
  assert (Hgr : forall x, mem x <> None -> m1 x <> None)
      by (intros x Hx; repeat apply wbytes_grows; exact Hx) end.
  split.
  { unfold FillWin6aA.RI. destruct Hz as (Hsc & Hw & Hp & Hh & Hzs & Hin).
    split.
    { unfold zst. split; [|split; [|split; [|split; [|split]]]].
      - eapply (dsl_scalars_agree s6a_segs _ _ _ [(sp - 288, 288)]); [exact Hsc | exact Hag | | lia | unfold dsl_SIZE; lia].
        apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_nil].
      - unfold dsl_windowA in *. rewrite Vwl in Hw |- *.
        eapply (cells_agree_out s6a_segs [(sp - 288, 288)]); [exact Hag | | cbn; lia | lia | lia | exact Hw].
        apply disj_franges_cons; [lia | apply disj_franges_nil].
      - unfold dsl_prevA in *. rewrite Vpl in Hp |- *.
        eapply (cells_agree_out s6a_segs [(sp - 288, 288)]); [exact Hag | | cbn; lia | lia | lia | exact Hp].
        apply disj_franges_cons; [lia | apply disj_franges_nil].
      - unfold dsl_headA in *. rewrite Vhl in Hh |- *.
        eapply (cells_agree_out s6a_segs [(sp - 288, 288)]); [exact Hag | | cbn; lia | lia | lia | exact Hh].
        apply disj_franges_cons; [lia | apply disj_franges_nil].
      - eapply (zsl_scalars_agree s6a_segs [(sp - 288, 288)]); [exact Hzs | exact Hag | | lia | unfold zsl_SIZE; lia].
        apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil].
      - unfold zsl_input in *.
        eapply (cells_agree_out s6a_segs [(sp - 288, 288)]); [exact Hag | | cbn; lia | lia | lia | exact Hin].
        apply disj_franges_cons; [lia | apply disj_franges_nil]. }
    assert (Hsp3 : 288 <= sp <= 2 ^ 63) by lia.
    split.
    { unfold FillWin6aA.FWSA, FillWin6aA.fs_list. clear - Hsp3. cbn [FillWin6aA.slots].
      repeat match goal with |- _ /\ _ => split end; try exact I; frame_tower Hsp3. }
    split.
    { unfold FillWin6aA.FWL, FillWin6aA.fl_list1, FillWin6aA.fl_list2. clear - Hsp3 US8. cbn [FillWin6aA.slots].
      (* the kit writes the granule offsets `Z.land x 7 + 3`; the run stores them as `x mod 2 ^ 3 + 3` *)
      rewrite !fwp_land7.
      repeat match goal with |- _ /\ _ => split end; try exact I; frame_tower Hsp3. }
    split; [intros x Hx; unfold FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK in Hx;
            repeat apply wbytes_grows; apply MF; lia|].
    split; [intros x Hx; repeat apply wbytes_grows; exact (fp_mapS _ _ _ _ _ _ _ _ _ _ _ HFW x Hx)|].
    split; [intros x Hx; repeat apply wbytes_grows; exact (fp_mapW _ _ _ _ _ _ _ _ _ _ _ HFW x Hx)|].
    split; [intros x Hx; repeat apply wbytes_grows; exact (fp_mapP _ _ _ _ _ _ _ _ _ _ _ HFW x Hx)|].
    split; [intros x Hx; repeat apply wbytes_grows; exact (fp_mapH _ _ _ _ _ _ _ _ _ _ _ HFW x Hx)|].
    split; [intros x Hx; repeat apply wbytes_grows; exact (fp_mapZ _ _ _ _ _ _ _ _ _ _ _ HFW x Hx)|].
    split.
    { eapply agree_out_weaken; [exact Hag|]. intros x Hx. cbn in Hx.
      unfold FillWin6aA.LF, FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK.
      cbn [in_franges]. left. lia. }
    split; [exact Hgr|].
    apply (proj1 ROM_local mem _ HROM0). intros x Hx. apply Hag. intros HG. cbn in HG.
    apply (HLFimg (bv_unsigned x)); [|exact Hx].
    unfold FillWin6aA.LF, FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK.
    cbn [in_franges]. left. lia. }
  split; [unfold FillWin6aA.CSTL; repeat split; assumption|].
  split.
  { unfold FillWin6aA.LREGSA, FillWin6aA.LREGSC.
    symex_reg HR (1%bv : reg) as A1. symex_reg HR (2%bv : reg) as A2. symex_reg HR (8%bv : reg) as A8.
    symex_reg HR (9%bv : reg) as A9. symex_reg HR (14%bv : reg) as A14. symex_reg HR (16%bv : reg) as A16.
    symex_reg HR (17%bv : reg) as A17. symex_reg HR (19%bv : reg) as A19. symex_reg HR (23%bv : reg) as A23.
    symex_reg HR (24%bv : reg) as A24. symex_reg HR (25%bv : reg) as A25. symex_reg HR (26%bv : reg) as A26.
    symex_reg HR (27%bv : reg) as A27.
    repeat split; assumption. }
  fr_weak Hfr.
Qed.

End Walk.
End FXG.
