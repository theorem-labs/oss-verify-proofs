(*                      (             HELPER for the owner             , who publishes;                                     ):     SPEED EDITION of the owner's                                 md5                                 , PROOF ONLY (every 11-15 statement, Definition and Lemma statement unchanged; ADDED: the proof-helper lemmas of the twin edition (shS_outk / shS_top / shWS_out / stkS_out / winS_out / shW_top / shW_rd0 / shAccS), word for word but stkS_out's proof (the AU frame's unfold list), and tactic definitions only). It carries              's ASan     edition of the twin (placed                                md5                                 ): the open form of symexF, the helper block, runs one element per sentence (site 2's stack-region goals too) and the first closer sweep one sentence per goal, by shape first (lk_close) then the AU closer list (AU counts from       fwd2 over                    ). *)
(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                               1 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(* BOTH twin (                       ,           's piece                             ; start bytes: the ASan text
   F/lead/tree D6A/FillWinF6aD.v         ; the both-only structure is        's 11-02 both text
                                                      , re-read on both-patched.dis          l.97563-     ): the piece
   starts at read_buf's return (f + 0x4a8, a0 = n, the registers Both/D6A/FillWinF6aC.RBCREGS): lookahead += n,
   then either to the loop test (f + 0x774) or, with lookahead + insert >= 3, ins_h from window[str] and
   window[str + 1] (UBSan's pointer, null and shift checks on the way: f_fill_window+0x510 .. f_fill_window+0x580) to the insert loop's head
   (f + 0x5d8, t1 = insert). The reads (LKR0 / LKR1) and the directions (3 / 17) are the code's, read in the
   listing; the cfg is the kit's fwCA (its stops hold f + 0x5d8 and f + 0x774 and none inside the pieces). *)
(*                            's D6A/FillWinF6aD replayed in the footprint form (D6A/FillWinF6aK: FWF, symexF, mstepsF); the rest of this text is        's. *)
(*         (ASan deflate side,           ): fill_window on the dsl ASan image, the rest of the loop body (the twin of
   D6U/FillWin6uC): lookahead += n (f + 0x514), then either straight to the loop test (f + 0x758) or, with
   lookahead + insert >= 3, ins_h from window[str] and window[str + 1] and the insert loop (f + 0x620, each pass
   shadow-checked); the loop test (back to f + 0x144, or out to f + 0x8ec). *)

(*               no 11-15 address literal is left in comments: the listing addresses (both-patched.dis e786d02d, which sits
   0xde8 above the       Both table in deflate.c's code) are written function + offset (                      ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrApi6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWin6aA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWinF6aC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWinF6aK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   (*               #[local], the     's        zify-flag        *)
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Local Ltac symexF_acc_hook0 ::= fwf_hook.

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
(* both: UBSan's nonzero window (the caller's TrApi6a.UBT) *)
Hypothesis HUBT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.UBT S p.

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
Local Abbreviation LREGSP := (FillWin6aA.LREGSP S sp).
Local Abbreviation RBCREGS := (FillWinF6aC.RBCREGS S sp).
Local Abbreviation SHW_RI := (FillWin6aA.SHW_RI mem S sp p zp ds ra regs0 ROM HFW HSHW HAM HLFimg).
Local Abbreviation RI_lookahead := (FillWin6aA.RI_lookahead mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_ins_h := (FillWin6aA.RI_ins_h mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).

Local Ltac open_fw := open_fwpre HFW;
  unfold FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK in *.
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
  unfold mapped, FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK, dsl_SIZE, zsl_SIZE
    in MF, MS, MW, MP, MH, MZ;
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

(* a read of a window / head / prev element through its cells fact *)
Local Ltac cells_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?f ?i =>
      match goal with
      | Hc : cells sg m ?P ?st ?w ?N f |- _ =>
          eapply (cell_read_at sg m a w (f i));
          [ replace a with (P + st * i)
              by (rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; rewrite ?szwrap32_small by lia; lia);
            apply Hc; lia
          | symmetry; apply Z.mod_small; cbn -[wb pb]; first [apply wb_range | apply pb_range] ]
      end
  end.

Local Ltac sz_close :=
  lazymatch goal with
  | |- szwrap 32 ?a mod 2 ^ 64 <> 0 =>
      let E := fresh "E" in intros E; apply (proj1 (szwrap32_u64_zero a ltac:(lia))) in E; lia
  | |- szwrap 32 ?a mod 2 ^ 64 = 0 => apply (proj2 (szwrap32_u64_zero a ltac:(lia))); lia
  | |- context [szwrap 32 ?a mod 2 ^ 64] => rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.szwrap32_u64 a) by lia; destruct (Z.ltb_spec a (2 ^ 31)); lia
  end.

(* a closer for a run's side goals only, never the main goal (FillWinF6aB's) *)
Local Ltac side_only tac := lazymatch goal with _ : regs_ok _ _ _ |- _ => idtac | |- _ => tac end.
(* both's UBSan checks (FillWinF6aB's): no wrap, nonzero, aligned; the comparisons' ifs split, then arithmetic *)
Local Ltac ubs_close :=
  side_only ltac:(repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end;
                  first [ lia | cbn; lia | rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia
                        | Z.div_mod_to_equations; lia ]).

(* the pins at f + 0x4a8: RBCREGS's (LREGSC, s2 / s4 / s6) and a0 = n (EVar 41) *)
Definition LPN : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LPC ++ [(18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 120)) 3); (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 112)) 3);
                      (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5932)) 3); (10, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 41)].

(* lookahead += n, the reads up to the insert test: lookahead's shadow slot / shadow, lookahead, insert's shadow,
   insert, &strstart's slot (ra) *)
Definition LKR0 : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 180)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 42); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 43); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172))].

(*               (             helper, proof only): the open form of              's ASan D edition, word for word *)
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
(*               (proof only): fo_sok_pre / fo_sok_one of              's ASan B edition (its open form), word for word *)
Local Ltac fo_sok_pre := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end.
Local Ltac fo_sok_one := try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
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
    fwf_ensure HF HFW; symexF_open s6a_segs fwCA 90%nat dirs rdv pins
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 65537); (42%nat, 65537); (43%nat, 65537);
       (44%nat, 65537); (45%nat, 32); (46%nat, 65536)] NoRegions
      [S; sp; W; PV; HD; strm; INP; ws; hs; n; ds_lookahead s; ds_insert s; ds_strstart s; ds_hash_shift s;
       ds_hash_mask s] NoVals
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.

(*               (             helper, proof only):              's ASan D helper block, word for word but stkS_out's proof (the AU frame's unfold list) *)
(*                   (proof only): side-goal shapes that cost 5-8 s each in the closer sweeps (fwa_lia's div/mod tries
   over every hidden fact), proved once from HAM's band (LayoutA.amem_rng: LowMem or HighMem below 2^47) *)
Lemma shS_outk : forall c k, 0 <= c <= 5968 -> 0 <= k ->
  (S + c) / 2 ^ 3 + 2147450881 <= S + k \/ S + 5936 <= (S + c) / 2 ^ 3 + 2147450880.
Proof using HAM.
  intros c k Hc Hk. pose proof HAM as (A1 & _). unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in A1.
  destruct A1 as [[L1 L2] | [L1 L2]]; [right | left]; Z.div_mod_to_equations; lia.
Qed.
Lemma shS_top : forall c, 0 <= c <= 5968 -> (S + c) / 2 ^ 3 + 2147450881 <= 2 ^ 64.
Proof using HAM.
  intros c Hc. pose proof HAM as (A1 & _). unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in A1.
  destruct A1 as [[L1 L2] | [L1 L2]]; Z.div_mod_to_equations; lia.
Qed.
Lemma shWS_out : forall y k, 0 <= y < 2 * ds_w_size ds -> 0 <= k ->
  (p_window p + y) / 2 ^ 3 + 2147450881 <= S + k \/ S + 5936 <= (p_window p + y) / 2 ^ 3 + 2147450880.
Proof using HAM HFW.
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
Proof using HFW. intros a b c d Ha Hb Hc Hd. apart 0%nat 1%nat.
  unfold FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK in *. lia. Qed.   (*            the AU frame's unfold list (open_fw's) *)
Lemma winS_out : forall y a b, 0 <= y < 2 * ds_w_size ds -> 0 <= a -> b <= 5968 ->
  p_window p + y + 1 <= S + a \/ S + b <= p_window p + y.
Proof using HFW. intros y a b Hy Ha Hb. apart 1%nat 2%nat. lia. Qed.
Lemma shW_top : forall y, 0 <= y < 2 * ds_w_size ds -> (p_window p + y) / 2 ^ 3 + 2147450881 <= 2 ^ 64.
Proof using HAM HFW.
  intros y Hy. pose proof HAM as (_ & A2 & _).
  pose proof (wf_wsr _ _ _ (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW)) as Lws.
  unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in A2.
  destruct A2 as [[M1 M2] | [M1 M2]]; Z.div_mod_to_equations; lia.
Qed.
Lemma shW_rd0 : forall M y, shz0 s6a_segs M (p_window p) (2 * ds_w_size ds) -> 0 <= y < 2 * ds_w_size ds ->
  exists bs, rdn s6a_segs M (zw ((p_window p + y) / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0.
Proof using HAM HFW.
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
Proof using HF HFW. intros c Hc. fwf_open HF HFW. fwf_hook. Qed.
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

Local Ltac open_lk m s HRI HW HK HL :=
  open_fw; open_wf HW;
  let Kwl := fresh "Kwl" in let Kpl := fresh "Kpl" in let Khl := fresh "Khl" in let Kin := fresh "Kin" in
  let Kwr := fresh "Kwr" in let Kws := fresh "Kws" in let Khs := fresh "Khs" in
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs);
  let AMB := fresh "AMB" in pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB;
  let UB := fresh "UB" in pose proof HUB as UB;
  destruct UB as [US8 US1 UST1 UST8 UHD2 UPV2 UINP];
  let UWIN1 := fresh "UWIN1" in pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.ubt_win1 _ _ HUBT) as UWIN1;
  pose proof HL as ((P2 & P8 & P9 & P19 & P23 & P24 & P25 & P26 & P27) & P18 & P20 & P22 & P1);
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
    [ refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hwin); intros i Hi; symmetry; apply wb_get; [|rewrite Kwl; exact Hi];
      intros j Hj; apply (wf_wb _ _ _ HW); rewrite <- Kwl; exact Hj | ]
  end;
  apart 0%nat 1%nat; apart 0%nat 2%nat; apart 1%nat 2%nat.

(** lookahead += n; lookahead + insert < 3: on to the loop test (f + 0x774, a2 = lookahead); ra = &strstart again *)
Lemma lk_smallA : forall regs m s n,
  RI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> CSTL s -> RBCREGS regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw n -> 0 <= n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s + n <= 2 * ws - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s + n + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s < 3 ->
  let s' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_lookahead s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s + n) in
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x4a8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x774)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ RI m' s' /\ CSTL s' /\ LREGSP R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s + n)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aC.fwk = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAM HD2 HF HFW HLFimg HSHW HUB HUBT PV2 ROM_local.
  intros regs m s n HRI HW HK HL H10 Hn Hln Hsm s'. open_lk m s HRI HW HK HL.
  clear HROM. fwa_hide.
  run_lk s n [false; false; true] LKR0.
  (*               (2) (             helper, proof only;              's method): run branches one element per sentence, last first (count       fwd2: 7 accesses, 11 side conditions; fo_sok whole) *)
  6: fo_acc_pre.
  12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc.
  5: fo_sok. 4: fo_fb. 3: fo_vb. 2: fo_pins.
  1: fo_sc_pre.
  11: symex_cbn; symex_auto. 10: symex_cbn; symex_auto. 9: symex_cbn; symex_auto. 8: symex_cbn; symex_auto. 7: symex_cbn; symex_auto. 6: symex_cbn; symex_auto. 5: symex_cbn; symex_auto. 4: symex_cbn; symex_auto. 3: symex_cbn; symex_auto. 2: symex_cbn; symex_auto. 1: symex_cbn; symex_auto.
  (*               (proof only): the first closer sweep one sentence per goal, last first (      fwd2: 10 goals, the main goal included); the old sweep after them as a guard *)
  10: try solve [lk_close | sz_close].
  9: try solve [lk_close | sz_close].
  8: try solve [lk_close | sz_close].
  7: try solve [lk_close | sz_close].
  6: try solve [lk_close | sz_close].
  5: try solve [lk_close | sz_close].
  4: try solve [lk_close | sz_close].
  3: try solve [lk_close | sz_close].
  2: try solve [lk_close | sz_close].
  1: try solve [lk_close | sz_close].
  all: try solve [lk_close | sz_close]. Time all: try solve [ubs_close].
  fwa_unhide.
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    try lazymatch type of Hms with context [Z_to_le_bytes 4 (szwrap 32 ?e)] =>
      rewrite (szwrap32_small e) in Hms by lia; replace e with (ds_lookahead s + n) in Hms by lia end;
    eexists R, _; split; [exact Hms|];
    split; [apply RI_lookahead; [exact HRI | exact HK]|];
    split; [apply FillWin6aA.CSTL_lookahead; exact HK|];
    split;
    [ unfold FillWin6aA.LREGSP, FillWin6aA.LREGSA, FillWin6aA.LREGSC; repeat split;
      first [ regkeep Hfr; assumption
            | let Ax := fresh "Ax" in lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as Ax end;
              rewrite Ax; rewrite ?szwrap32_small by lia; first [reflexivity | f_equal; lia] ]
    | split;
      [ let Ax := fresh "Ax" in symex_reg HR (12%bv : reg) as Ax; rewrite Ax; rewrite ?szwrap32_small by lia;
        first [reflexivity | f_equal; lia]
      | fr_weak Hfr ] ]
  end.
Qed.

(** the insert loop's registers at its head (f + 0x5d8, both): t1 = insert, a2 = lookahead, a4 = str, a3 = window,
    a7 = ~window (UBSan's no-wrap bound), a5 = ins_h's shadow address, a6 = hash_shift, t0 = hash_mask, s5 = insert's
    shadow address *)
Definition ILREGSA (R : bvmap 5 word) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (str : Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw str /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw W
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.lxor W (-1)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 128) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_shift s) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_mask s)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5932) / 2 ^ 3 + 2147450880).

(* lookahead + insert >= 3: then strstart's shadow slot / shadow, the window field's shadow slot / shadow, strstart,
   &window's slot, the window, window[str]'s shadow, ins_h's shadow, window[str], &hash_shift's slot, its shadow,
   hash_shift, window[str + 1]'s shadow, &hash_mask's slot, its shadow, window[str + 1], hash_mask (the run already
   holds ins_h's and insert's shadow bytes and insert, so their second loads take no entry) *)
Definition LKR1 : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  LKR0 ++ [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 96)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 44); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 96)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34);
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EApp1 0%nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ESub (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 44) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 43)));
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 144)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 45);
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 140)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EApp1 0%nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ESub (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 44) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 43)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 1))); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 46)].

(** lookahead += n; lookahead + insert >= 3: ins_h from window[str] and window[str + 1] (str = strstart - insert),
    to the insert loop's head *)
Lemma lk_bigA : forall regs m s n,
  RI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> CSTL s -> RBCREGS regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw n -> 0 <= n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s + n <= 2 * ws - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s ->
  3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s + n + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s ->
  let str := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s in
  let s1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_lookahead s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s + n) in
  let s2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_ins_h s1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) str) in
  let s3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_ins_h s2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.update_hash s2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_ins_h s2) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) (str + 1))) in
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x4a8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x5d8)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ RI m' s3 /\ CSTL s3 /\ LREGSP R /\ ILREGSA R s3 str
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aC.fwk = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAM HD2 HF HFW HLFimg HSHW HUB HUBT PV2 ROM_local.
  intros regs m s n HRI HW HK HL H10 Hn Hln Hbig str s1 s2 s3. open_lk m s HRI HW HK HL.
  clear HROM. fwa_hide.
  run_lk s n [false; false; false; false; false; false; false; false; false; false; false; false; false; false; false;
              false; false] LKR1.
  (*               (2) (             helper, proof only;              's method): run branches one element per sentence, last first (count       fwd2: 30 accesses, 52 side conditions; fo_sok whole) *)
  6: fo_acc_pre.
  35: try symexF_acc. 34: try symexF_acc. 33: try symexF_acc. 32: try symexF_acc. 31: try symexF_acc. 30: try symexF_acc. 29: try symexF_acc. 28: try symexF_acc. 27: try symexF_acc. 26: try symexF_acc. 25: try symexF_acc. 24: try symexF_acc. 23: try symexF_acc. 22: try symexF_acc. 21: try symexF_acc. 20: try symexF_acc. 19: try symexF_acc. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc.
  (*               (proof only): the stack-region goals one per sentence, last first (      fwd4: 16; fo_sok was 4.04 s) *)
  5: fo_sok_pre.
  20: fo_sok_one. 19: fo_sok_one. 18: fo_sok_one. 17: fo_sok_one. 16: fo_sok_one. 15: fo_sok_one. 14: fo_sok_one. 13: fo_sok_one. 12: fo_sok_one. 11: fo_sok_one. 10: fo_sok_one. 9: fo_sok_one. 8: fo_sok_one. 7: fo_sok_one. 6: fo_sok_one. 5: fo_sok_one.
  4: fo_fb. 3: fo_vb. 2: fo_pins.
  1: fo_sc_pre.
  52: symex_cbn; symex_auto. 51: symex_cbn; symex_auto. 50: symex_cbn; symex_auto. 49: symex_cbn; symex_auto. 48: symex_cbn; symex_auto. 47: symex_cbn; symex_auto. 46: symex_cbn; symex_auto. 45: symex_cbn; symex_auto. 44: symex_cbn; symex_auto. 43: symex_cbn; symex_auto. 42: symex_cbn; symex_auto. 41: symex_cbn; symex_auto. 40: symex_cbn; symex_auto. 39: symex_cbn; symex_auto. 38: symex_cbn; symex_auto. 37: symex_cbn; symex_auto. 36: symex_cbn; symex_auto. 35: symex_cbn; symex_auto. 34: symex_cbn; symex_auto. 33: symex_cbn; symex_auto. 32: symex_cbn; symex_auto. 31: symex_cbn; symex_auto. 30: symex_cbn; symex_auto. 29: symex_cbn; symex_auto. 28: symex_cbn; symex_auto. 27: symex_cbn; symex_auto. 26: symex_cbn; symex_auto. 25: symex_cbn; symex_auto. 24: symex_cbn; symex_auto. 23: symex_cbn; symex_auto. 22: symex_cbn; symex_auto. 21: symex_cbn; symex_auto. 20: symex_cbn; symex_auto. 19: symex_cbn; symex_auto. 18: symex_cbn; symex_auto. 17: symex_cbn; symex_auto. 16: symex_cbn; symex_auto. 15: symex_cbn; symex_auto. 14: symex_cbn; symex_auto. 13: symex_cbn; symex_auto. 12: symex_cbn; symex_auto. 11: symex_cbn; symex_auto. 10: symex_cbn; symex_auto. 9: symex_cbn; symex_auto. 8: symex_cbn; symex_auto. 7: symex_cbn; symex_auto. 6: symex_cbn; symex_auto. 5: symex_cbn; symex_auto. 4: symex_cbn; symex_auto. 3: symex_cbn; symex_auto. 2: symex_cbn; symex_auto. 1: symex_cbn; symex_auto.
  (*               (proof only): the first closer sweep one sentence per goal, last first (      fwd2: 36 goals, the main goal included); the old sweep after them as a guard *)
  36: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  35: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  34: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  33: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  32: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  31: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  30: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  29: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  28: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  27: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  26: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  25: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  24: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  23: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  22: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  21: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  20: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  19: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  18: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  17: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  16: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  15: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  14: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  13: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  12: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  11: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  10: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  9: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  8: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  7: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  6: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  5: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  4: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  3: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  2: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  1: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  all: try solve [lk_close | sz_close | cells_rd | rewrite ?Z.mod_small by lia; first [sh_rd | cells_rd]].
  all: try solve [cbn [fam]; rewrite Z.mod_small by lia; cells_rd].
  all: try solve [ubs_close].
  fwa_unhide.
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    change (ds_strstart s - ds_insert s) with str in Hms;
    cbn [fam] in Hms;
    rewrite !(wb_get (ds_window s) ltac:(intros j Hj; apply (wf_wb _ _ _ HW); rewrite <- Kwl; exact Hj)) in Hms
      by (rewrite Kwl; lia);
    rewrite (update_hash_sllw s2 (arr_get (ds_window s) str) (ds_hash_shift s) (arr_get (ds_window s) (str + 1))
               (ds_hash_mask s)) in Hms by (subst s2 s1; dsred; try reflexivity; lia);
    eexists R, _; split; [exact Hms|]; clear Hms;
    subst s3 s2 s1 str;
    split;
    [ apply RI_ins_h;
      [ apply RI_ins_h; [apply RI_lookahead; [exact HRI | exact HK] | apply FillWin6aA.CSTL_lookahead; exact HK]
      | apply FillWin6aA.CSTL_ins_h, FillWin6aA.CSTL_lookahead; exact HK ] |];
    split; [apply FillWin6aA.CSTL_ins_h, FillWin6aA.CSTL_ins_h, FillWin6aA.CSTL_lookahead; exact HK|];
    split; [unfold FillWin6aA.LREGSP, FillWin6aA.LREGSA, FillWin6aA.LREGSC | unfold ILREGSA; dsred]; repeat split;
    first [ regkeep Hfr; assumption
          | let Ax := fresh "Ax" in lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as Ax end;
            rewrite Ax; rewrite ?szwrap32_small by lia; first [reflexivity | f_equal; lia]
          | fr_weak Hfr ]
  end.
Qed.

End Walk.
End FXG.
