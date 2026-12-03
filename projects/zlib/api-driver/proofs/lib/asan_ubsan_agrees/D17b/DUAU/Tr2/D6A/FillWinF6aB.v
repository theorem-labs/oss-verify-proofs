(*                      (             HELPER for the owner             , who publishes;                                     ):     SPEED EDITION of the owner's                                 md5                                 , PROOF ONLY (every 11-15 statement, Definition and Lemma statement unchanged; ADDED: the 3 proof-helper lemmas shS_out / shS_top / shAccS of the twin edition, word for word, and tactic definitions only). It carries              's ASan     edition of the twin (placed                                md5                                 ): the open form of symexF, the helper block (shS_out / shS_top / fwaF_close3, shAccS / fwf_hook_fast / sh_rd_fast), runs one element per sentence and closer sweeps one sentence per goal (AU counts from        fwb2 / fwb3 over                    ); and sl2_fin in single steps (sl2_fin_a, sl2_fin_b, sl2_fin_c1 .. c7, LREGSP's 13 register goals one sentence each; the same tactics in the same order); at the two sl2 sites the UBSan closer goal 6 goes to sgn_close / ubs_close directly and the guard sweep that only retried it is dropped. *)
(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                               1 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(*                            's D6A/FillWinF6aB replayed in the footprint form (D6A/FillWinF6aK: FWF, symexF, mstepsF); the rest of this text is        's. *)
(*         (ASan deflate side,           ): fill_window on the dsl ASan image, the slide (the twin of               's
   pieces): the loop head (f + 0x144) to the no-slide join (f + 0x370) or to the window copy through __asan_memcpy, the
   field updates, slide_hash's two loops (inlined, each element shadow-checked), and more += wsize. *)
(* BOTH twin (                       ,           's piece                             ; start bytes: the ASan text
   above, F/lead/tree D6A/FillWinF6aB.v; the both-only structure follows        's 11-02 both text
                                              30c6c29d, re-read on the current both code, both-patched.dis e786d02d):
   the slide on the both fill_window, over Both/D6A/FillWin6aA (r5) and FillWinF6aK.
   - the loop head f + 0x14c reads window_size, lookahead, strstart and w_size through the frame slots that hold their
     addresses and shadow addresses (HDRDS,                                   ), computes more (a5) and the three
     shadow offsets of LREGSP (s2 s4 s6), and branches at f + 0x1b0: no slide to f + 0x404;
   - the slide: __asan_memcpy(window, window + ws, ws - more) at f + 0x1fc (UBSan: window + ws does not wrap and is
     not 0 from a nonzero window: HUBT's window), more spilled to SP + 72 (FWX), back at f + 0x200;
   - then (sl2) match_start, strstart, block_start -= ws (UBSan's signed check on block_start - ws), insert clipped. *)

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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflSlow6_6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrApi6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWin6aA.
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
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
(* both: UBSan's nonzero window (the caller's TrApi6a.UBT) *)
Hypothesis HUBT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.UBT S p.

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
Local Abbreviation LREGSC := (FillWin6aA.LREGSC S sp).
Local Abbreviation LREGSP := (FillWin6aA.LREGSP S sp).
(* BOTH: the kit's FWX takes the frame only (its one slot holds the pass's value) *)
Local Abbreviation FWX := (FillWin6aA.FWX sp).
Local Abbreviation SHW_RI := (FillWin6aA.SHW_RI mem S sp p zp ds ra regs0 ROM HFW HSHW HAM HLFimg).
Local Abbreviation RI_slot := (FillWin6aA.RI_slot mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).

Local Ltac open_fw := open_fwpre HFW;
  unfold FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK in *.
Local Ltac apart i j := apart_of HFW i j.

(* the slots and fields a run reads, as rdn facts on m; the shadow facts on m; the disjunctions hidden *)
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

Definition moreof (s : deflate_state) : Z := 2 * ws - ds_strstart s - ds_lookahead s.

(* a closer for a run's side goals only, never the main goal *)
Local Ltac side_only tac := lazymatch goal with _ : regs_ok _ _ _ |- _ => idtac | |- _ => tac end.
Local Ltac via1 H := lazymatch goal with |- getr _ ?r = _ => rewrite (H r eq_refl) end.
(* both's UBSan checks: a pointer plus an offset neither wraps nor reaches 0 from a nonzero base; the comparisons'
   ifs split, then arithmetic *)
Local Ltac ubs_close :=
  side_only ltac:(repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end;
                  first [ lia | cbn; lia | Z.div_mod_to_equations; lia ]).
(* UBSan's signed check on block_start - ws, at the 64-bit signed views *)
Local Ltac sgn_close Hsx :=
  side_only ltac:(
    rewrite ?Hsx;
    repeat match goal with |- context [szwrap 64 (?a - ?b mod 2 ^ 64)] =>
      rewrite (szwrap_of_mod 64 (a - b mod 2 ^ 64) (a - b) ltac:(lia)
                 ltac:(rewrite Zminus_mod_idemp_r; reflexivity)), (szwrap64_small (a - b)) by lia end;
    repeat match goal with |- context [szwrap 64 (?a mod 2 ^ 64 - ?b)] =>
      rewrite (szwrap_of_mod 64 (a mod 2 ^ 64 - b) (a - b) ltac:(lia)
                 ltac:(rewrite Zminus_mod_idemp_l; reflexivity)), (szwrap64_small (a - b)) by lia end;
    repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end;
    first [ reflexivity | lia ]).

(* the head reads (both, l.97348-     ): window_size, lookahead, strstart, w_size, each behind its shadow check, from
   the slots that hold their addresses (sp - 200 .. sp - 112), then ws - MIN_LOOKAHEAD's slot (sp - 208) *)
Definition HDRDS : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 104)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 180)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 104)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39));
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 41);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 80)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 42);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 80)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit (-262)))].

(*               (             helper, proof only): the open form of              's ASan     edition, word for word *)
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
Local Ltac run_h s dirs rds :=
  let pins := eval vm_compute in LPA in
  let rdv := eval vm_compute in rds in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCA 60%nat dirs rdv pins
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 65537); (42%nat, 65537)] NoRegions
      [S; sp; W; PV; HD; strm; INP; ws; hs; ds_lookahead s; ds_strstart s] NoVals
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.

(*               (             helper, proof only):              's ASan     helper block, word for word *)
(*                   (proof only): the state's shadow bytes lie outside the state and below 2^64 (from HAM's band,
   LayoutA.amem_rng: LowMem gives the right disjunct, HighMem the left); fwaF_close3 = these on the two goal shapes the
   z49       found slow, else fwaF_close *)
Lemma shS_out : forall c, 0 <= c <= 5968 ->
  (S + c) / 2 ^ 3 + 2147450881 <= S + 80 \/ S + 5936 <= (S + c) / 2 ^ 3 + 2147450880.
Proof using HAM.
  intros c Hc. pose proof HAM as (A1 & _). unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in A1.
  destruct A1 as [[L1 L2] | [L1 L2]]; [right | left]; Z.div_mod_to_equations; lia.
Qed.
Lemma shS_top : forall c, 0 <= c <= 5968 -> (S + c) / 2 ^ 3 + 2147450881 <= 2 ^ 64.
Proof using HAM.
  intros c Hc. pose proof HAM as (A1 & _). unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in A1.
  destruct A1 as [[L1 L2] | [L1 L2]]; Z.div_mod_to_equations; lia.
Qed.
Local Ltac fwaF_close3 :=
  lazymatch goal with
  | |- (S + ?c) / 2 ^ 3 + 2147450881 <= S + 80 \/ S + 5936 <= (S + ?c) / 2 ^ 3 + 2147450880 =>
      apply (shS_out c); lia
  | |- (S + ?c) / 2 ^ 3 + 2147450881 <= 2 ^ 64 => apply (shS_top c); lia
  | _ => fwaF_close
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

(* the pass registers after the head (s2 / s4 / s6 = the three shadow offsets), from a run's final registers *)
Local Ltac lregsp_fin HL HR Hfr :=
  let A18 := fresh "A18" in let A20 := fresh "A20" in let A22 := fresh "A22" in
  symex_reg HR (18%bv : reg) as A18; symex_reg HR (20%bv : reg) as A20; symex_reg HR (22%bv : reg) as A22;
  split; [eapply FillWin6aA.LREGSA_via; [exact HL | exact Hfr | reflexivity]|];
  split; [exact A18|]; split; [exact A20 | exact A22].

(** * f + 0x14c (both) -> the read_buf part f + 0x404 when strstart < ws + MAX_DIST: no store; a5 = more *)
Lemma h_noslideA : forall regs m s,
  RI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> CSTL s -> LREGSA regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s < ws + (ws - 262) ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x14c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x404)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ LREGSP R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (moreof s)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 13; 15; 18; 20; 22]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAM HD2 HF HFW HLFimg HSHW PV2.
  intros regs m s HRI HW HK HL Hns. open_fw. open_wf HW.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  pose proof HL as ((P2 & P8 & P9 & P19 & P23 & P24 & P25 & P26 & P27) & P1).
  open_ri HRI.
  cellS Hz dsl_window_size C104. rewrite Vwsz in C104. cellS Hz dsl_lookahead C180. cellS Hz dsl_strstart C172.
  cellS Hz dsl_w_size C80. rewrite Kws in C80. unfold cell in C104, C180, C172, C80.
  clear HROM. fwa_hide.
  Time run_h s [false; false; false; false; true] HDRDS.
  (*               (2) (             helper, proof only;              's method): run branches one element per sentence, last first (count       fwb2: 15 accesses, 7 stack-region goals, 20 side conditions) *)
  6: fo_acc_pre.
  20: try symexF_acc. 19: try symexF_acc. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc.
  5: fo_sok_pre.
  11: fo_sok_one. 10: fo_sok_one. 9: fo_sok_one. 8: fo_sok_one. 7: fo_sok_one. 6: fo_sok_one. 5: fo_sok_one.
  4: fo_fb. 3: fo_vb. 2: fo_pins.
  1: fo_sc_pre.
  20: symex_cbn; symex_auto. 19: symex_cbn; symex_auto. 18: symex_cbn; symex_auto. 17: symex_cbn; symex_auto. 16: symex_cbn; symex_auto. 15: symex_cbn; symex_auto. 14: symex_cbn; symex_auto. 13: symex_cbn; symex_auto. 12: symex_cbn; symex_auto. 11: symex_cbn; symex_auto. 10: symex_cbn; symex_auto. 9: symex_cbn; symex_auto. 8: symex_cbn; symex_auto. 7: symex_cbn; symex_auto. 6: symex_cbn; symex_auto. 5: symex_cbn; symex_auto. 4: symex_cbn; symex_auto. 3: symex_cbn; symex_auto. 2: symex_cbn; symex_auto. 1: symex_cbn; symex_auto.
  (*               (proof only): the closer sweep one sentence per goal, last first (      fwb3: 14 goals, the main goal included); the old sweep after them *)
  14: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  13: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  12: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  11: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  10: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  Time all: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  Time all: try solve [ubs_close].
  fwa_unhide.
  lazymatch goal with H : mstepsF _ _ _ (mkst ?R _ _ _) |- _ => exists R; split; [exact H|] end.
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _ |- _ =>
    split; [lregsp_fin HL HR Hfr|];
    let A15 := fresh "A15" in symex_reg HR (15%bv : reg) as A15;
    split; [rewrite A15; unfold moreof; rewrite ?szwrap32_small by lia; f_equal; lia | fr_weak Hfr]
  end.
Qed.

(* the slide's registers at the memcpy call and after it (both: s1 = ws, s5 = &lookahead until f + 0x26c) *)
Definition SLREGS (regs : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + -288) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ws /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 180)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5932) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 120)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 128) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 112) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 88)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 120) / 2 ^ 3) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 112) / 2 ^ 3)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5932) / 2 ^ 3).

(** * the slide branch (both): f + 0x14c -> the __asan_memcpy call (window[0 .. n) := window[ws .. ws + n), n =
    strstart + lookahead - ws), returning to f + 0x200; more spilled to SP + 72 *)
Lemma h_slideA : forall regs m s,
  RI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> CSTL s -> LREGSA regs ->
  ws + (ws - 262) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x14c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memcpy) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ RI m' s /\ FWX m' (moreof s) /\ SLREGS R
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x200))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw W /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + ws) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s - ws)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 9; 10; 11; 12; 13; 15; 18; 20; 21; 22]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAM HD2 HF HFW HLFimg HSHW HUBT PV2 ROM_local.
  intros regs m s HRI HW HK HL Hsl. open_fw. open_wf HW.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  pose proof HL as ((P2 & P8 & P9 & P19 & P23 & P24 & P25 & P26 & P27) & P1).
  open_ri HRI. apart 0%nat 1%nat. apart 0%nat 2%nat.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.ubt_win1 _ _ HUBT) as UWIN1.
  cellS Hz dsl_window_size C104. rewrite Vwsz in C104. cellS Hz dsl_lookahead C180. cellS Hz dsl_strstart C172.
  cellS Hz dsl_w_size C80. rewrite Kws in C80. cellS Hz dsl_window C96.
  unfold cell in C104, C180, C172, C80, C96.
  clear HROM. fwa_hide.
  Time run_h s [false; false; false; false; false; false; false; false]
    (HDRDS ++ [RVal (EAdd (EShr (EAdd (EVar 32) (ELit 96)) 3) (ELit 2147450880)); RVal (ELit 0);
               RVal (EAdd (EVar 32) (ELit 96)); RVal (EVar 34); RVal (EVar 39)]).
  (*               (2) (             helper, proof only;              's method): run branches one element per sentence, last first (count       fwb2: 22 accesses, 9 stack-region goals, 28 side conditions) *)
  6: fo_acc_pre.
  27: try symexF_acc. 26: try symexF_acc. 25: try symexF_acc. 24: try symexF_acc. 23: try symexF_acc. 22: try symexF_acc. 21: try symexF_acc. 20: try symexF_acc. 19: try symexF_acc. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc.
  5: fo_sok_pre.
  13: fo_sok_one. 12: fo_sok_one. 11: fo_sok_one. 10: fo_sok_one. 9: fo_sok_one. 8: fo_sok_one. 7: fo_sok_one. 6: fo_sok_one. 5: fo_sok_one.
  4: fo_fb. 3: fo_vb. 2: fo_pins.
  1: fo_sc_pre.
  28: symex_cbn; symex_auto. 27: symex_cbn; symex_auto. 26: symex_cbn; symex_auto. 25: symex_cbn; symex_auto. 24: symex_cbn; symex_auto. 23: symex_cbn; symex_auto. 22: symex_cbn; symex_auto. 21: symex_cbn; symex_auto. 20: symex_cbn; symex_auto. 19: symex_cbn; symex_auto. 18: symex_cbn; symex_auto. 17: symex_cbn; symex_auto. 16: symex_cbn; symex_auto. 15: symex_cbn; symex_auto. 14: symex_cbn; symex_auto. 13: symex_cbn; symex_auto. 12: symex_cbn; symex_auto. 11: symex_cbn; symex_auto. 10: symex_cbn; symex_auto. 9: symex_cbn; symex_auto. 8: symex_cbn; symex_auto. 7: symex_cbn; symex_auto. 6: symex_cbn; symex_auto. 5: symex_cbn; symex_auto. 4: symex_cbn; symex_auto. 3: symex_cbn; symex_auto. 2: symex_cbn; symex_auto. 1: symex_cbn; symex_auto.
  (*               (proof only): the closer sweep one sentence per goal, last first (      fwb3: 17 goals, the main goal included); the old sweep after them *)
  17: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  16: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  15: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  14: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  13: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  12: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  11: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  10: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  Time all: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  Time all: try solve [ubs_close].
  fwa_unhide.
  lazymatch goal with H : mstepsF _ _ _ (mkst ?R _ ?m' _) |- _ => exists R, m'; split; [exact H|] end.
  assert (Hsp3 : 288 <= sp <= 2 ^ 63) by lia.
  split.
  { repeat (apply RI_slot; [ | exact HK | lia | rewrite length_Z_to_le_bytes; lia]). exact HRI. }
  split.
  { unfold FillWin6aA.FWX, FillWin6aA.fx_list. cbn [FillWin6aA.slots]. split; [|exact I].
    lazymatch goal with |- cell _ (wbytes ?m0 (zw ?a) (Z_to_le_bytes 8 ?v)) _ _ _ =>
      replace (Z_to_le_bytes 8 v) with (Z_to_le_bytes 8 (moreof s))
        by (apply Z_to_le_bytes_eqm; unfold moreof; change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64);
            rewrite ?szwrap32_small by lia; rewrite ?Z.mod_mod by lia; f_equal; lia);
      apply cell_write_same; [lia | lia] end. }
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _ |- _ =>
    let A1 := fresh "A1" in let A9 := fresh "A9" in let A21 := fresh "A21" in let A10 := fresh "A10" in
    let A11 := fresh "A11" in let A12 := fresh "A12" in let A18 := fresh "A18" in let A20 := fresh "A20" in
    let A22 := fresh "A22" in
    symex_reg HR (1%bv : reg) as A1; symex_reg HR (9%bv : reg) as A9; symex_reg HR (21%bv : reg) as A21;
    symex_reg HR (10%bv : reg) as A10; symex_reg HR (11%bv : reg) as A11; symex_reg HR (12%bv : reg) as A12;
    symex_reg HR (18%bv : reg) as A18; symex_reg HR (20%bv : reg) as A20; symex_reg HR (22%bv : reg) as A22;
    split; [unfold SLREGS; repeat split; first [assumption | via1 Hfr; assumption]|];
    split; [exact A1|]; split; [exact A10|]; split; [exact A11|];
    split; [rewrite A12; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; f_equal; lia | fr_weak Hfr]
  end.
Qed.

Local Abbreviation RI_updW := (FillWin6aA.RI_updW mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_below := (FillWin6aA.RI_below mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation FWX_write_other := (FillWin6aA.FWX_write_other mem S sp p zp ds HFW).

(** * __asan_memcpy(window, window + ws, n), the slide's copy, with sp at the frame base (both: f + 0x200 back):
    memcpy's write, and the runtime's window below the frame (its shadow zero before and after), nothing else; the
    frame (SP + 72's more, FWX) kept *)
Lemma slide_copyA : forall regs m s n v72,
  RI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> CSTL s -> FWX m v72 -> SLREGS regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x200)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw W -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + ws) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw n -> 0 <= n <= ws ->
  let w' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_blit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) 0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) ws n in
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memcpy) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x200)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ RI m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_window s w') /\ CSTL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_window s w') /\ FWX m' v72 /\ SLREGS R
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_mem_clob = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using AMEMCPY HAM HD2 HF HFW HLFimg HSHW PV2 ROM_local.
  intros regs m s n v72 HRI HW HK HX HL H1 H10 H11 H12 Hn w'. open_fw. open_wf HW.
  destruct HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  pose proof HRI as (Hz & _ & _ & MF & _ & MW & _ & _ & _ & _ & _ & HRM).
  unfold mapped, FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK in MF, MW.
  pose proof (proj2 ROM_local m HRM) as HMI.
  pose proof (SHW_RI _ _ HRI) as (RTC & _ & _ & SSW & _ & _ & _ & _ & SSK & WW & _).
  unfold FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK in SSK.
  destruct Hz as (_ & Hwin & _). unfold dsl_windowA in Hwin. rewrite Kwl in Hwin.
  apart 0%nat 2%nat.
  set (bs := fbytes (arr_get (ds_window s)) ws (Z.to_nat n)).
  assert (Hrd : rdn s6a_segs m (zw (W + ws)) (Z.to_nat n) = Some bs).
  { subst bs. apply (cells_rdn s6a_segs m W (2 * ws)); try lia. exact Hwin. }
  assert (Hlen : length bs = Z.to_nat n) by (subst bs; apply fbytes_length).
  assert (HSW : stk_shz0 s6a_segs m (sp - 288) 4096).
  { unfold stk_shz0 in *. eapply shz0_sub; [exact SSK | lia | lia | lia | lia]. }
  pose proof (fwf_facts _ _ _ _ _ _ _ HFW HF) as (FI & _ & FK & _ & FW & _ & _ & _ & _ & _ & FWw & _).
  destruct (AMEMCPY RNG m regs W (W + ws) (Z.to_nat n) bs (zw (addr! (AddrAU.f_fill_window + 0x200))) (sp - 288) Hrd
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros x Hx; apply MW; lia)
              ltac:(intros Hp; split;
                      [ apply shz0_shz; [lia | lia | eapply shz0_sub; [exact SSW | lia | lia | lia | lia]]
                      | split; [apply shz0_shz; [lia | lia | eapply shz0_sub; [exact SSW | lia | lia | lia | lia]]|];
                        split;
                        [ apply (asan_win_rwin m W (2 * ws)); [exact WW | lia | lia | lia | lia]
                        | apply (asan_win_rwin m W (2 * ws)); [exact WW | lia | lia | lia | lia] ] ])
              RTC HMI ltac:(unfold HIGHMEM_LO, AM_STK; lia) ltac:(lia) ltac:(unfold AM_STK; exact HSW)
              ltac:(intros x Hx; apply MF; unfold AM_STK in Hx; lia)
              ltac:(unfold AM_STK; lia) ltac:(unfold AM_STK; lia)
              ltac:(apply ret_ok_zw; [lia | reflexivity])
              H1 ltac:(change (reg_get regs 2) with (getr regs 2); rewrite (proj1 HL); f_equal; lia) H10 H11
              ltac:(rewrite Z2Nat.id by lia; exact H12)
              FI ltac:(eapply rng_sub; [exact FK | unfold AM_STK; lia | unfold AM_STK; lia])
              ltac:(eapply rng_sub; [exact FW | lia | lia]) ltac:(eapply rng_sub; [exact FW | lia | lia])
              ltac:(intros Hp; split; eapply fwf_wsr_sub; [exact FWw | lia | lia | lia | exact FWw | lia | lia | lia]))
    as (R & m' & Hms & R10 & R2 & Hfr & Hag & HSW' & HGR' & HMI').
  replace (zw AddrAU.f___asan_memcpy) with ((waddr! AddrAU.f___asan_memcpy) : word) in Hms by (apply bv_eq; reflexivity).
  symex_pc_lit_in Hms.
  exists R, m'. split; [exact Hms|].
  assert (AGW : agree_out [(W, Z.of_nat (length bs))] m (wbytes m (zw W) bs)).
  { apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia]. }
  assert (HSW0 : stk_shz0 s6a_segs (wbytes m (zw W) bs) (sp - 288) 4096).
  { unfold stk_shz0 in *. eapply shz0_agree; [exact AGW | | exact HSW].
    apply nogap_apart_shadow; [ | lia | lia | lia]. intros x [Hx|[]]. pose proof HAM as (_ & AMW & _).
    unfold amem_rng, SHB, HIGHMEM_LO in *. lia. }
  assert (Hag' : agree_out [(sp - 4384, 4096)] (wbytes m (zw W) bs) m').
  { replace (sp - 4384) with (sp - 288 - 4096) by lia. apply (stk_out_tighten _ _ (sp - 288) 4096 Hag HSW0 HSW'); lia. }
  assert (Hl' : arr_len w' = 2 * ws) by (subst w'; rewrite arr_len_blit; exact Kwl).
  assert (HRIW : RI (wbytes m (zw W) bs) (set_window s w')).
  { eapply (RI_updW m _ s w' 0 n HRI ltac:(unfold FillWin6aA.CSTL; tauto)).
    - replace (W + 0) with W by lia. replace (n - 0) with (Z.of_nat (length bs)) by lia.
      apply memcpy_agree_out; lia.
    - intros x Hx. apply wbytes_grows. exact Hx.
    - lia. - lia. - lia.
    - exact Hl'.
    - pose proof (cells_wbytes_bytes s6a_segs m W (2 * ws) (arr_get (ds_window s)) 0 bs Hwin
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hc.
      replace (W + 0) with W in Hc by lia.
      refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros i Hi. cbn beta. subst w'.
      rewrite arr_get_blit. unfold arr_inb. rewrite Kwl, Hlen.
      destruct (Z.leb_spec 0 i), (Z.ltb_spec i (0 + Z.of_nat (Z.to_nat n))), (Z.ltb_spec i (0 + Z.max 0 n)),
        (Z.ltb_spec i (2 * ws)); cbn [andb]; try reflexivity; try lia.
      subst bs. rewrite fbytes_nth; [f_equal; lia | lia |].
      intros j Hj. apply (wf_wb _ _ _ HW). lia. }
  split.
  { apply (RI_below _ m' _ HRIW ltac:(apply FillWin6aA.CSTL_set_window; [unfold FillWin6aA.CSTL; tauto | exact Hl'])).
    - eapply agree_out_weaken; [exact Hag'|]. intros x Hx.
      unfold FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK.
      cbn in Hx |- *. lia.
    - intros x Hx.
      destruct (Z_lt_dec (bv_unsigned x) (sp - 4384)) as [L|L];
        [| destruct (Z_lt_dec (bv_unsigned x) (sp - 288)) as [L2|L2]].
      + rewrite (Hag' x) by (cbn; lia). exact Hx.
      + apply HGR'. apply MF. lia.
      + rewrite (Hag' x) by (cbn; lia). exact Hx. }
  split; [apply FillWin6aA.CSTL_set_window; [unfold FillWin6aA.CSTL; tauto | exact Hl']|].
  split.
  { eapply (FillWin6aA.FWX_agree sp _ _ _); [ | exact Hag' | intros x Hx [Hin|[]]; lia | lia].
    apply FWX_write_other; [exact HX | lia | lia | lia]. }
  split; [unfold SLREGS in *; repeat split; via1 Hfr; tauto | exact Hfr].
Qed.

Local Abbreviation slide_fields := (FillWin6aA.slide_fields ds).
Local Abbreviation RI_match_start := (FillWin6aA.RI_match_start mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_strstart := (FillWin6aA.RI_strstart mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_block_start := (FillWin6aA.RI_block_start mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_insert := (FillWin6aA.RI_insert mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).

(* the field updates' reads (both, in the code's order:                                     /             ):
   match_start's slot, shadow and value (41), strstart's shadow slot / shadow, &strstart and &block_start from their
   slots, strstart (42), block_start's shadow, block_start (43), insert's shadow, insert (44), &hash_size's slot;
   w_size's shadow slot / shadow, hash_size's shadow, &w_size, w_size; head's shadow, hash_size, head *)
Definition SL2RDS : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 176)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 41);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 152)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 42); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 43); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 44); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 132));
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 80)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 80)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 40); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36)].

Local Ltac run_sl2 s1 dirs :=
  let pins := eval vm_compute in
    [(2, EAdd (EVar 33) (ELit (-288))); (8, ELit 3); (9, EVar 39); (21, EAdd (EVar 32) (ELit 180));
     (19, EAdd (EVar 32) (ELit 5932)); (23, ELit 2147450880); (24, EAdd (EVar 32) (ELit 120));
     (25, EAdd (EVar 32) (ELit 128)); (26, EAdd (EVar 32) (ELit 112)); (27, EAdd (EVar 32) (ELit 88));
     (18, EShr (EAdd (EVar 32) (ELit 120)) 3); (20, EShr (EAdd (EVar 32) (ELit 112)) 3);
     (22, EShr (EAdd (EVar 32) (ELit 5932)) 3)] in
  let rdv := eval vm_compute in SL2RDS in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCA 80%nat dirs rdv pins
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 2 ^ 32); (42%nat, 65537); (43%nat, 2 ^ 64);
       (44%nat, 65537)] NoRegions
      [S; sp; W; PV; HD; strm; INP; ws; hs; ds_match_start s1; ds_strstart s1; ds_block_start s1 mod 2 ^ 64;
       ds_insert s1] NoVals
      (fam (ds_window s1) (ds_head s1) (ds_prev s1) (cs_input (ds_strm s1))) F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.

Local Ltac sl2_fin RR KK E1 E2 HX HL :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    rewrite ?E1, ?E2, ?(szwrap32_small (ds_strstart _ - _)) in Hms by lia;
    eexists R, _; split; [exact Hms|];
    split; [exact RR|]; split; [exact KK|];
    split; [repeat (apply FWX_write_other; [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                            | rewrite ?length_Z_to_le_bytes; cbn; lia ]); exact HX|];
    let A1 := fresh "A1" in let A9 := fresh "A9" in let A10 := fresh "A10" in
    let A13 := fresh "A13" in let A12 := fresh "A12" in let A11 := fresh "A11" in
    symex_reg HR (1%bv : reg) as A1; symex_reg HR (9%bv : reg) as A9;
    symex_reg HR (10%bv : reg) as A10; symex_reg HR (13%bv : reg) as A13; symex_reg HR (12%bv : reg) as A12;
    symex_reg HR (11%bv : reg) as A11;
    split; [unfold FillWin6aA.LREGSP, FillWin6aA.LREGSA, FillWin6aA.LREGSC; unfold SLREGS in HL;
            repeat split; first [assumption | via1 Hfr; tauto]|];
    split; [rewrite A10; change (2 ^ 1) with 2; f_equal; lia|];
    split; [rewrite A13; change (2 ^ 1) with 2; f_equal; lia|];
    split; [rewrite A12; rewrite ?Z.mod_small by lia; f_equal; lia|];
    split; [rewrite A11; rewrite ?Z.mod_small by lia; f_equal; lia|];
    fr_weak Hfr
  end.

(*               (             helper, proof only): sl2_fin in three sentences: sl2_fin_a (the run's exit and RI / CSTL), sl2_fin_b (FWX), sl2_fin_c (the registers); the same tactics in the same order *)
Local Ltac sl2_fin_a RR KK E1 E2 :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    rewrite ?E1, ?E2, ?(szwrap32_small (ds_strstart _ - _)) in Hms by lia;
    eexists R, _; split; [exact Hms|];
    split; [exact RR|]; split; [exact KK|]
  end.
Local Ltac sl2_fin_b HX :=
    split; [repeat (apply FWX_write_other; [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                            | rewrite ?length_Z_to_le_bytes; cbn; lia ]); exact HX|].
Local Ltac sl2_fin_c HL :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _ |- _ =>
    let A1 := fresh "A1" in let A9 := fresh "A9" in let A10 := fresh "A10" in
    let A13 := fresh "A13" in let A12 := fresh "A12" in let A11 := fresh "A11" in
    symex_reg HR (1%bv : reg) as A1; symex_reg HR (9%bv : reg) as A9;
    symex_reg HR (10%bv : reg) as A10; symex_reg HR (13%bv : reg) as A13; symex_reg HR (12%bv : reg) as A12;
    symex_reg HR (11%bv : reg) as A11;
    split; [unfold FillWin6aA.LREGSP, FillWin6aA.LREGSA, FillWin6aA.LREGSC; unfold SLREGS in HL;
            repeat split; first [assumption | via1 Hfr; tauto]|];
    split; [rewrite A10; change (2 ^ 1) with 2; f_equal; lia|];
    split; [rewrite A13; change (2 ^ 1) with 2; f_equal; lia|];
    split; [rewrite A12; rewrite ?Z.mod_small by lia; f_equal; lia|];
    split; [rewrite A11; rewrite ?Z.mod_small by lia; f_equal; lia|];
    fr_weak Hfr
  end.
(*               (             helper, proof only): sl2_fin_c in seven sentences (9.49 s u as one); the same tactics in the same order *)
Local Ltac sl2_fin_c1 :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _ |- _ =>
    let A1 := fresh "A1" in let A9 := fresh "A9" in let A10 := fresh "A10" in
    let A13 := fresh "A13" in let A12 := fresh "A12" in let A11 := fresh "A11" in
    symex_reg HR (1%bv : reg) as A1; symex_reg HR (9%bv : reg) as A9;
    symex_reg HR (10%bv : reg) as A10; symex_reg HR (13%bv : reg) as A13; symex_reg HR (12%bv : reg) as A12;
    symex_reg HR (11%bv : reg) as A11
  end.
Local Ltac sl2_fin_c2 HL :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _ |- _ =>
    split; [unfold FillWin6aA.LREGSP, FillWin6aA.LREGSA, FillWin6aA.LREGSC; unfold SLREGS in HL;
            repeat split; first [assumption | via1 Hfr; tauto]|]
  end.
Local Ltac sl2_fin_c3 H := split; [rewrite H; change (2 ^ 1) with 2; f_equal; lia|].
Local Ltac sl2_fin_c4 H := split; [rewrite H; change (2 ^ 1) with 2; f_equal; lia|].
Local Ltac sl2_fin_c5 H := split; [rewrite H; rewrite ?Z.mod_small by lia; f_equal; lia|].
Local Ltac sl2_fin_c6 H := split; [rewrite H; rewrite ?Z.mod_small by lia; f_equal; lia|].
Local Ltac sl2_fin_c7 := lazymatch goal with Hfr : forall r : reg, _ |- _ => fr_weak Hfr end.

(* the common opening of sl2's two branches *)
Local Ltac sl2_open HRI HK HL :=
  open_fw;
  let Kwl := fresh "Kwl" in let Kpl := fresh "Kpl" in let Khl := fresh "Khl" in let Kin := fresh "Kin" in
  let Kwr := fresh "Kwr" in let Kws := fresh "Kws" in let Khs := fresh "Khs" in
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs);
  let AMB := fresh "AMB" in pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB;
  let HUB' := fresh "HUB'" in pose proof HUB as HUB';
  let US8 := fresh "US8" in let US1 := fresh "US1" in let UST1 := fresh "UST1" in let UST8 := fresh "UST8" in
  let UHD2 := fresh "UHD2" in let UPV2 := fresh "UPV2" in let UINP := fresh "UINP" in
  destruct HUB' as [US8 US1 UST1 UST8 UHD2 UPV2 UINP];
  let P2 := fresh "P2" in let P8 := fresh "P8" in let P9 := fresh "P9" in let P21 := fresh "P21" in
  let P19 := fresh "P19" in let P23 := fresh "P23" in let P24 := fresh "P24" in let P25 := fresh "P25" in
  let P26 := fresh "P26" in let P27 := fresh "P27" in let P18 := fresh "P18" in let P20 := fresh "P20" in
  let P22 := fresh "P22" in
  pose proof HL as (P2 & P8 & P9 & P21 & P19 & P23 & P24 & P25 & P26 & P27 & P18 & P20 & P22);
  open_ri HRI; apart 0%nat 1%nat.

(** * f + 0x200 (both; memcpy's return) -> the head loop's head f + 0x2fc: match_start, strstart, block_start -= ws
    (UBSan's signed check on block_start), insert clipped to strstart; s1 = &lookahead again; then the head loop's
    start (a0 = head + 2 hs - 2, a3 = head + 2 hs, a2 = hs, a1 = ws; UBSan: no wrap, nonzero, head 2-aligned).
    sl2_ltA: insert > strstart - ws, so insert is clipped to strstart - ws (14 branches,             ) *)
Lemma sl2_ltA : forall regs m s1 v72,
  RI m s1 -> CSTL s1 -> FWX m v72 -> SLREGS regs ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_match_start s1 < 2 ^ 32 -> ws <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s1 <= 2 * ws -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s1 ->
  - 2 ^ 62 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start s1 < 2 ^ 62 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s1 - ws < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s1 ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x200)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x2fc)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ RI m' (slide_fields s1) /\ CSTL (slide_fields s1) /\ FWX m' v72 /\ LREGSP R
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (HD + 2 * hs + -2) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (HD + 2 * hs) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hs
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ws
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 9; 10; 11; 12; 13; 14; 15; 16]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAM HD2 HF HFW HLFimg HSHW HUB PV2 ROM_local.
  intros regs m s1 v72 HRI HK HX HL Hmsr Hstr Hins Hbs HB. sl2_open HRI HK HL.
  cellS Hz dsl_match_start C176. cellS Hz dsl_block_start C152. cellS Hz dsl_strstart C172.
  cellS Hz dsl_insert C5932. cellS Hz dsl_hash_size C132. cellS Hz dsl_head C120. cellS Hz dsl_w_size C80.
  rewrite Khs in C132. rewrite Kws in C80.
  unfold cell in C176, C152, C172, C5932, C132, C120, C80.
  pose proof (Z.mod_pos_bound (ds_block_start s1) (2 ^ 64) ltac:(lia)) as BR.
  destruct (DeflSlow6_6_free.bs_facts (ds_block_start s1) ltac:(lia)) as (Hsx & _ & _).
  unfold FillWin6aA.slide_fields.
  set (s2 := set_match_start s1 (wrap32 (ds_match_start s1 - ws))).
  set (s3 := set_strstart s2 (ds_strstart s1 - ws)).
  set (s4 := set_block_start s3 (ds_block_start s1 - ws)).
  assert (E1 : Z_to_le_bytes 4 (szwrap 32 (ds_match_start s1 - ws)) = Z_to_le_bytes 4 (wrap32 (ds_match_start s1 - ws))).
  { apply Z_to_le_bytes_eqm. rewrite wrap32_mod. change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32).
    rewrite szwrap_eqm, Z.mod_mod by lia. reflexivity. }
  assert (E2 : Z_to_le_bytes 8 (ds_block_start s1 mod 2 ^ 64 - ws) = Z_to_le_bytes 8 (ds_block_start s1 - ws)).
  { apply Z_to_le_bytes_eqm. change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64). rewrite Zminus_mod_idemp_l. reflexivity. }
  pose proof (RI_match_start m s1 (wrap32 (ds_match_start s1 - ws)) HRI HK) as Ra.
  pose proof (FillWin6aA.CSTL_match_start ds s1 (wrap32 (ds_match_start s1 - ws)) HK) as Ka.
  pose proof (RI_strstart _ _ (ds_strstart s1 - ws) Ra Ka) as Rb.
  pose proof (FillWin6aA.CSTL_strstart ds _ (ds_strstart s1 - ws) Ka) as Kb.
  pose proof (RI_block_start _ _ (ds_block_start s1 - ws) Rb Kb) as R4.
  pose proof (FillWin6aA.CSTL_block_start ds _ (ds_block_start s1 - ws) Kb) as K4.
  fold s2 s3 s4 in R4, K4. clear Ra Ka Rb Kb.
  clear HROM. fwa_hide.
  destruct (Z.ltb_spec (ds_strstart s1 - ws) (ds_insert s1)) as [Lt|Ge]; [|exfalso; lia].
  pose proof (RI_insert _ s4 (ds_strstart s1 - ws) R4 K4) as R5.
  pose proof (FillWin6aA.CSTL_insert ds s4 (ds_strstart s1 - ws) K4) as K5.
  Time run_sl2 s1 [false; false; false; false; false; false; false; false; false; false; false; false; false;
                   false].
  (*               (2) (             helper, proof only;              's method): run branches one element per sentence, last first (count       fwb2: 27 accesses, 14 stack-region goals, 42 side conditions) *)
  6: fo_acc_pre.
  32: try symexF_acc. 31: try symexF_acc. 30: try symexF_acc. 29: try symexF_acc. 28: try symexF_acc. 27: try symexF_acc. 26: try symexF_acc. 25: try symexF_acc. 24: try symexF_acc. 23: try symexF_acc. 22: try symexF_acc. 21: try symexF_acc. 20: try symexF_acc. 19: try symexF_acc. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc.
  5: fo_sok_pre.
  18: fo_sok_one. 17: fo_sok_one. 16: fo_sok_one. 15: fo_sok_one. 14: fo_sok_one. 13: fo_sok_one. 12: fo_sok_one. 11: fo_sok_one. 10: fo_sok_one. 9: fo_sok_one. 8: fo_sok_one. 7: fo_sok_one. 6: fo_sok_one. 5: fo_sok_one.
  4: fo_fb. 3: fo_vb. 2: fo_pins.
  1: fo_sc_pre.
  42: symex_cbn; symex_auto. 41: symex_cbn; symex_auto. 40: symex_cbn; symex_auto. 39: symex_cbn; symex_auto. 38: symex_cbn; symex_auto. 37: symex_cbn; symex_auto. 36: symex_cbn; symex_auto. 35: symex_cbn; symex_auto. 34: symex_cbn; symex_auto. 33: symex_cbn; symex_auto. 32: symex_cbn; symex_auto. 31: symex_cbn; symex_auto. 30: symex_cbn; symex_auto. 29: symex_cbn; symex_auto. 28: symex_cbn; symex_auto. 27: symex_cbn; symex_auto. 26: symex_cbn; symex_auto. 25: symex_cbn; symex_auto. 24: symex_cbn; symex_auto. 23: symex_cbn; symex_auto. 22: symex_cbn; symex_auto. 21: symex_cbn; symex_auto. 20: symex_cbn; symex_auto. 19: symex_cbn; symex_auto. 18: symex_cbn; symex_auto. 17: symex_cbn; symex_auto. 16: symex_cbn; symex_auto. 15: symex_cbn; symex_auto. 14: symex_cbn; symex_auto. 13: symex_cbn; symex_auto. 12: symex_cbn; symex_auto. 11: symex_cbn; symex_auto. 10: symex_cbn; symex_auto. 9: symex_cbn; symex_auto. 8: symex_cbn; symex_auto. 7: symex_cbn; symex_auto. 6: symex_cbn; symex_auto. 5: symex_cbn; symex_auto. 4: symex_cbn; symex_auto. 3: symex_cbn; symex_auto. 2: symex_cbn; symex_auto. 1: symex_cbn; symex_auto.
  (*               (proof only): the closer sweep one sentence per goal, last first (      fwb3: 25 goals, the main goal included); the old sweep after them *)
  25: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  24: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  23: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  22: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  21: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  20: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  19: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  18: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  17: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  16: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  15: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  14: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  13: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  12: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  11: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  10: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [sgn_close Hsx | ubs_close] end.   (*                a UBSan goal (fwe1: fwaF_close3 failed on it in 6 s) *)
  5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  (*               (proof only): the guard sweep dropped here (it only retried the UBSan goal 6; fwe1 6.0 s) *)
  Time all: try solve [sgn_close Hsx | ubs_close].
  fwa_unhide. sl2_fin_a R5 K5 E1 E2. sl2_fin_b HX. sl2_fin_c1. split. 1: unfold FillWin6aA.LREGSP, FillWin6aA.LREGSA, FillWin6aA.LREGSC; unfold SLREGS in HL. 1: repeat split.
  (*               (proof only): LREGSP's 13 register goals one sentence each, last first (sl2_fin_c2's tactics) *)
  13: first [assumption | via1 Hfr; tauto]. 12: first [assumption | via1 Hfr; tauto]. 11: first [assumption | via1 Hfr; tauto]. 10: first [assumption | via1 Hfr; tauto]. 9: first [assumption | via1 Hfr; tauto]. 8: first [assumption | via1 Hfr; tauto]. 7: first [assumption | via1 Hfr; tauto]. 6: first [assumption | via1 Hfr; tauto]. 5: first [assumption | via1 Hfr; tauto]. 4: first [assumption | via1 Hfr; tauto]. 3: first [assumption | via1 Hfr; tauto]. 2: first [assumption | via1 Hfr; tauto]. 1: first [assumption | via1 Hfr; tauto].
  sl2_fin_c3 A10. sl2_fin_c4 A13. sl2_fin_c5 A12. sl2_fin_c6 A11. sl2_fin_c7.
Qed.

(** sl2's second branch (both): insert <= strstart - ws, no clip (13 branches,             ) *)
Lemma sl2_geA : forall regs m s1 v72,
  RI m s1 -> CSTL s1 -> FWX m v72 -> SLREGS regs ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_match_start s1 < 2 ^ 32 -> ws <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s1 <= 2 * ws -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s1 ->
  - 2 ^ 62 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start s1 < 2 ^ 62 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s1 - ws ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x200)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x2fc)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ RI m' (slide_fields s1) /\ CSTL (slide_fields s1) /\ FWX m' v72 /\ LREGSP R
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (HD + 2 * hs + -2) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (HD + 2 * hs) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hs
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ws
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 9; 10; 11; 12; 13; 14; 15; 16]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAM HD2 HF HFW HLFimg HSHW HUB PV2 ROM_local.
  intros regs m s1 v72 HRI HK HX HL Hmsr Hstr Hins Hbs HB. sl2_open HRI HK HL.
  cellS Hz dsl_match_start C176. cellS Hz dsl_block_start C152. cellS Hz dsl_strstart C172.
  cellS Hz dsl_insert C5932. cellS Hz dsl_hash_size C132. cellS Hz dsl_head C120. cellS Hz dsl_w_size C80.
  rewrite Khs in C132. rewrite Kws in C80.
  unfold cell in C176, C152, C172, C5932, C132, C120, C80.
  pose proof (Z.mod_pos_bound (ds_block_start s1) (2 ^ 64) ltac:(lia)) as BR.
  destruct (DeflSlow6_6_free.bs_facts (ds_block_start s1) ltac:(lia)) as (Hsx & _ & _).
  unfold FillWin6aA.slide_fields.
  set (s2 := set_match_start s1 (wrap32 (ds_match_start s1 - ws))).
  set (s3 := set_strstart s2 (ds_strstart s1 - ws)).
  set (s4 := set_block_start s3 (ds_block_start s1 - ws)).
  assert (E1 : Z_to_le_bytes 4 (szwrap 32 (ds_match_start s1 - ws)) = Z_to_le_bytes 4 (wrap32 (ds_match_start s1 - ws))).
  { apply Z_to_le_bytes_eqm. rewrite wrap32_mod. change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32).
    rewrite szwrap_eqm, Z.mod_mod by lia. reflexivity. }
  assert (E2 : Z_to_le_bytes 8 (ds_block_start s1 mod 2 ^ 64 - ws) = Z_to_le_bytes 8 (ds_block_start s1 - ws)).
  { apply Z_to_le_bytes_eqm. change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64). rewrite Zminus_mod_idemp_l. reflexivity. }
  pose proof (RI_match_start m s1 (wrap32 (ds_match_start s1 - ws)) HRI HK) as Ra.
  pose proof (FillWin6aA.CSTL_match_start ds s1 (wrap32 (ds_match_start s1 - ws)) HK) as Ka.
  pose proof (RI_strstart _ _ (ds_strstart s1 - ws) Ra Ka) as Rb.
  pose proof (FillWin6aA.CSTL_strstart ds _ (ds_strstart s1 - ws) Ka) as Kb.
  pose proof (RI_block_start _ _ (ds_block_start s1 - ws) Rb Kb) as R4.
  pose proof (FillWin6aA.CSTL_block_start ds _ (ds_block_start s1 - ws) Kb) as K4.
  fold s2 s3 s4 in R4, K4. clear Ra Ka Rb Kb.
  clear HROM. fwa_hide.
  destruct (Z.ltb_spec (ds_strstart s1 - ws) (ds_insert s1)) as [Lt|Ge]; [exfalso; lia|].
  Time run_sl2 s1 [false; false; false; false; false; false; true; false; false; false; false; false; false].
  (*               (2) (             helper, proof only;              's method): run branches one element per sentence, last first (count       fwb2: 25 accesses, 13 stack-region goals, 41 side conditions) *)
  6: fo_acc_pre.
  30: try symexF_acc. 29: try symexF_acc. 28: try symexF_acc. 27: try symexF_acc. 26: try symexF_acc. 25: try symexF_acc. 24: try symexF_acc. 23: try symexF_acc. 22: try symexF_acc. 21: try symexF_acc. 20: try symexF_acc. 19: try symexF_acc. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc.
  5: fo_sok_pre.
  17: fo_sok_one. 16: fo_sok_one. 15: fo_sok_one. 14: fo_sok_one. 13: fo_sok_one. 12: fo_sok_one. 11: fo_sok_one. 10: fo_sok_one. 9: fo_sok_one. 8: fo_sok_one. 7: fo_sok_one. 6: fo_sok_one. 5: fo_sok_one.
  4: fo_fb. 3: fo_vb. 2: fo_pins.
  1: fo_sc_pre.
  41: symex_cbn; symex_auto. 40: symex_cbn; symex_auto. 39: symex_cbn; symex_auto. 38: symex_cbn; symex_auto. 37: symex_cbn; symex_auto. 36: symex_cbn; symex_auto. 35: symex_cbn; symex_auto. 34: symex_cbn; symex_auto. 33: symex_cbn; symex_auto. 32: symex_cbn; symex_auto. 31: symex_cbn; symex_auto. 30: symex_cbn; symex_auto. 29: symex_cbn; symex_auto. 28: symex_cbn; symex_auto. 27: symex_cbn; symex_auto. 26: symex_cbn; symex_auto. 25: symex_cbn; symex_auto. 24: symex_cbn; symex_auto. 23: symex_cbn; symex_auto. 22: symex_cbn; symex_auto. 21: symex_cbn; symex_auto. 20: symex_cbn; symex_auto. 19: symex_cbn; symex_auto. 18: symex_cbn; symex_auto. 17: symex_cbn; symex_auto. 16: symex_cbn; symex_auto. 15: symex_cbn; symex_auto. 14: symex_cbn; symex_auto. 13: symex_cbn; symex_auto. 12: symex_cbn; symex_auto. 11: symex_cbn; symex_auto. 10: symex_cbn; symex_auto. 9: symex_cbn; symex_auto. 8: symex_cbn; symex_auto. 7: symex_cbn; symex_auto. 6: symex_cbn; symex_auto. 5: symex_cbn; symex_auto. 4: symex_cbn; symex_auto. 3: symex_cbn; symex_auto. 2: symex_cbn; symex_auto. 1: symex_cbn; symex_auto.
  (*               (proof only): the closer sweep one sentence per goal, last first (      fwb3: 25 goals, the main goal included); the old sweep after them *)
  25: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  24: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  23: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  22: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  21: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  20: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  19: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  18: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  17: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  16: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  15: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  14: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  13: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  12: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  11: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  10: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [sgn_close Hsx | ubs_close] end.   (*                a UBSan goal (fwe1: fwaF_close3 failed on it in 6 s) *)
  5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  (*               (proof only): the guard sweep dropped here (it only retried the UBSan goal 6; fwe1 6.0 s) *)
  Time all: try solve [sgn_close Hsx | ubs_close].
  fwa_unhide. sl2_fin_a R4 K4 E1 E2. sl2_fin_b HX. sl2_fin_c1. split. 1: unfold FillWin6aA.LREGSP, FillWin6aA.LREGSA, FillWin6aA.LREGSC; unfold SLREGS in HL. 1: repeat split.
  (*               (proof only): LREGSP's 13 register goals one sentence each, last first (sl2_fin_c2's tactics) *)
  13: first [assumption | via1 Hfr; tauto]. 12: first [assumption | via1 Hfr; tauto]. 11: first [assumption | via1 Hfr; tauto]. 10: first [assumption | via1 Hfr; tauto]. 9: first [assumption | via1 Hfr; tauto]. 8: first [assumption | via1 Hfr; tauto]. 7: first [assumption | via1 Hfr; tauto]. 6: first [assumption | via1 Hfr; tauto]. 5: first [assumption | via1 Hfr; tauto]. 4: first [assumption | via1 Hfr; tauto]. 3: first [assumption | via1 Hfr; tauto]. 2: first [assumption | via1 Hfr; tauto]. 1: first [assumption | via1 Hfr; tauto].
  sl2_fin_c3 A10. sl2_fin_c4 A13. sl2_fin_c5 A12. sl2_fin_c6 A11. sl2_fin_c7.
Qed.

(** * sl2: both branches *)
Lemma sl2A : forall regs m s1 v72,
  RI m s1 -> CSTL s1 -> FWX m v72 -> SLREGS regs ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_match_start s1 < 2 ^ 32 -> ws <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s1 <= 2 * ws -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s1 ->
  - 2 ^ 62 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start s1 < 2 ^ 62 ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x200)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x2fc)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ RI m' (slide_fields s1) /\ CSTL (slide_fields s1) /\ FWX m' v72 /\ LREGSP R
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (HD + 2 * hs + -2) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (HD + 2 * hs) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hs
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ws
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 9; 10; 11; 12; 13; 14; 15; 16]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAM HD2 HF HFW HLFimg HSHW HUB PV2 ROM_local.
  intros regs m s1 v72 HRI HK HX HL Hmsr Hstr Hins Hbs.
  destruct (Z.ltb_spec (ds_strstart s1 - ws) (ds_insert s1)) as [Lt|Ge].
  - exact (sl2_ltA regs m s1 v72 HRI HK HX HL Hmsr Hstr Hins Hbs Lt).
  - exact (sl2_geA regs m s1 v72 HRI HK HX HL Hmsr Hstr Hins Hbs Ge).
Qed.

End Walk.
End FXG.
