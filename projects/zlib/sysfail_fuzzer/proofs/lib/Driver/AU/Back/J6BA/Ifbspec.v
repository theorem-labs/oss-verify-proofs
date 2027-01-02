(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InffastCtxa. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import IfSpec6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require IfSpeca.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6B Require Import IfwLayout IfBkNowin.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6B Require IfBkRun. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6B Require IfBkSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require IfBkRunp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IfBkSpec6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IfFpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IfwCtxA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IfwShA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import Ifbrun.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Lemma iff_pre_of_bkA : forall (RNG : footprint) segs LFX DFX RLO RHI WLO mem sp ra s c r ZP S I0 P0,
  iff_pre_bkA segs LFX DFX RLO RHI WLO mem sp ra s c r ZP S I0 P0 ->
  rng RNG sp 272 -> rng RNG ZP 112 -> rng RNG S 7176 -> rng RNG I0 (arr_len (ic_input c)) ->
  rng RNG P0 (arr_len (ic_outbuf c)) -> rng RNG LFX 2048 -> rng RNG DFX 128 -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  rng_sh RNG ZP 112 -> rng_sh RNG S 7176 -> rng_sh RNG I0 (arr_len (ic_input c)) ->
  rng_sh RNG P0 (arr_len (ic_outbuf c)) -> rng_sh RNG LFX 2048 -> rng_sh RNG DFX 128 ->
  iff_pre_wA RNG segs LFX DFX RLO RHI WLO mem sp ra (snowin s) c r ZP S I0 P0 P0.
Proof using.
  intros RNG segs LFX DFX RLO RHI WLO mem sp ra s c r ZP S I0 P0 B Rf RZ RS RI RP RL RD Rimg SZ SS SI SP SL SD.
  pose proof (iba_P0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B) as HP. pose proof (iba_r_out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B) as HO. pose proof (iba_d_spP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B) as D1.
  pose proof (iba_d_PZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B) as D2. pose proof (iba_d_PS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B) as D3. pose proof (iba_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B) as HI.
  pose proof (iba_ZP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B) as HZ. pose proof (iba_S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B) as HS. pose proof (iba_I0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B) as HI0. pose proof (iba_fx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B) as HFX.
  unfold rng_sh in SZ, SS, SI, SP, SL, SD.
  destruct B. constructor; try assumption.
  all: cbn [snowin iset_window is_window arr_len arr_make arr_init fst] in *.
  all: let n := numgoals in guard n = 16.
  16: first [ apply fpsh_of; [lia | assumption] | first [ apply fpsh_of; [lia | assumption] | apply (rng_sub RNG P0 (arr_len (ic_outbuf c))); [exact RP | lia | lia] | apply (fpsh_sub RNG P0 (arr_len (ic_outbuf c))); [apply fpsh_of; [lia | exact SP] | lia | lia | lia] | unfold sep, cells in *; first [ intros; lia | lia ] ] ].
  15: first [ apply fpsh_of; [lia | assumption] | first [ apply fpsh_of; [lia | assumption] | apply (rng_sub RNG P0 (arr_len (ic_outbuf c))); [exact RP | lia | lia] | apply (fpsh_sub RNG P0 (arr_len (ic_outbuf c))); [apply fpsh_of; [lia | exact SP] | lia | lia | lia] | unfold sep, cells in *; first [ intros; lia | lia ] ] ].
  14: first [ apply (fpsh_sub RNG P0 (arr_len (ic_outbuf c))); [apply fpsh_of; [lia | exact SP] | lia | lia | lia] | first [ apply fpsh_of; [lia | assumption] | apply (rng_sub RNG P0 (arr_len (ic_outbuf c))); [exact RP | lia | lia] | apply (fpsh_sub RNG P0 (arr_len (ic_outbuf c))); [apply fpsh_of; [lia | exact SP] | lia | lia | lia] | unfold sep, cells in *; first [ intros; lia | lia ] ] ].
  13: first [ apply fpsh_of; [lia | assumption] | first [ apply fpsh_of; [lia | assumption] | apply (rng_sub RNG P0 (arr_len (ic_outbuf c))); [exact RP | lia | lia] | apply (fpsh_sub RNG P0 (arr_len (ic_outbuf c))); [apply fpsh_of; [lia | exact SP] | lia | lia | lia] | unfold sep, cells in *; first [ intros; lia | lia ] ] ].
  12: first [ apply fpsh_of; [lia | assumption] | first [ apply fpsh_of; [lia | assumption] | apply (rng_sub RNG P0 (arr_len (ic_outbuf c))); [exact RP | lia | lia] | apply (fpsh_sub RNG P0 (arr_len (ic_outbuf c))); [apply fpsh_of; [lia | exact SP] | lia | lia | lia] | unfold sep, cells in *; first [ intros; lia | lia ] ] ].
  11: first [ apply fpsh_of; [lia | assumption] | first [ apply fpsh_of; [lia | assumption] | apply (rng_sub RNG P0 (arr_len (ic_outbuf c))); [exact RP | lia | lia] | apply (fpsh_sub RNG P0 (arr_len (ic_outbuf c))); [apply fpsh_of; [lia | exact SP] | lia | lia | lia] | unfold sep, cells in *; first [ intros; lia | lia ] ] ].
  10: first [ apply fpsh_of; [lia | assumption] | first [ apply fpsh_of; [lia | assumption] | apply (rng_sub RNG P0 (arr_len (ic_outbuf c))); [exact RP | lia | lia] | apply (fpsh_sub RNG P0 (arr_len (ic_outbuf c))); [apply fpsh_of; [lia | exact SP] | lia | lia | lia] | unfold sep, cells in *; first [ intros; lia | lia ] ] ].
  9: first [ apply (rng_sub RNG P0 (arr_len (ic_outbuf c))); [exact RP | lia | lia] | first [ apply fpsh_of; [lia | assumption] | apply (rng_sub RNG P0 (arr_len (ic_outbuf c))); [exact RP | lia | lia] | apply (fpsh_sub RNG P0 (arr_len (ic_outbuf c))); [apply fpsh_of; [lia | exact SP] | lia | lia | lia] | unfold sep, cells in *; first [ intros; lia | lia ] ] ].
  8: first [ lia | first [ apply fpsh_of; [lia | assumption] | apply (rng_sub RNG P0 (arr_len (ic_outbuf c))); [exact RP | lia | lia] | apply (fpsh_sub RNG P0 (arr_len (ic_outbuf c))); [apply fpsh_of; [lia | exact SP] | lia | lia | lia] | unfold sep, cells in *; first [ intros; lia | lia ] ] ].
  7: first [ first [ match goal with H : sep ?X ?n ?P _ |- sep ?X ?n ?P 0 => unfold sep in H |- *; lia end | match goal with H : sep ?P _ ?X ?n |- sep ?X ?n ?P 0 => unfold sep in H |- *; lia end ] | first [ apply fpsh_of; [lia | assumption] | apply (rng_sub RNG P0 (arr_len (ic_outbuf c))); [exact RP | lia | lia] | apply (fpsh_sub RNG P0 (arr_len (ic_outbuf c))); [apply fpsh_of; [lia | exact SP] | lia | lia | lia] | unfold sep, cells in *; first [ intros; lia | lia ] ] ].
  6: first [ first [ match goal with H : sep ?X ?n ?P _ |- sep ?X ?n ?P 0 => unfold sep in H |- *; lia end | match goal with H : sep ?P _ ?X ?n |- sep ?X ?n ?P 0 => unfold sep in H |- *; lia end ] | first [ apply fpsh_of; [lia | assumption] | apply (rng_sub RNG P0 (arr_len (ic_outbuf c))); [exact RP | lia | lia] | apply (fpsh_sub RNG P0 (arr_len (ic_outbuf c))); [apply fpsh_of; [lia | exact SP] | lia | lia | lia] | unfold sep, cells in *; first [ intros; lia | lia ] ] ].
  5: first [ first [ match goal with H : sep ?X ?n ?P _ |- sep ?X ?n ?P 0 => unfold sep in H |- *; lia end | match goal with H : sep ?P _ ?X ?n |- sep ?X ?n ?P 0 => unfold sep in H |- *; lia end ] | first [ apply fpsh_of; [lia | assumption] | apply (rng_sub RNG P0 (arr_len (ic_outbuf c))); [exact RP | lia | lia] | apply (fpsh_sub RNG P0 (arr_len (ic_outbuf c))); [apply fpsh_of; [lia | exact SP] | lia | lia | lia] | unfold sep, cells in *; first [ intros; lia | lia ] ] ].
  4: first [ first [ match goal with H : sep ?X ?n ?P _ |- sep ?X ?n ?P 0 => unfold sep in H |- *; lia end | match goal with H : sep ?P _ ?X ?n |- sep ?X ?n ?P 0 => unfold sep in H |- *; lia end ] | first [ apply fpsh_of; [lia | assumption] | apply (rng_sub RNG P0 (arr_len (ic_outbuf c))); [exact RP | lia | lia] | apply (fpsh_sub RNG P0 (arr_len (ic_outbuf c))); [apply fpsh_of; [lia | exact SP] | lia | lia | lia] | unfold sep, cells in *; first [ intros; lia | lia ] ] ].
  3: first [ lia | first [ apply fpsh_of; [lia | assumption] | apply (rng_sub RNG P0 (arr_len (ic_outbuf c))); [exact RP | lia | lia] | apply (fpsh_sub RNG P0 (arr_len (ic_outbuf c))); [apply fpsh_of; [lia | exact SP] | lia | lia | lia] | unfold sep, cells in *; first [ intros; lia | lia ] ] ].
  2: first [ intros; lia | first [ apply fpsh_of; [lia | assumption] | apply (rng_sub RNG P0 (arr_len (ic_outbuf c))); [exact RP | lia | lia] | apply (fpsh_sub RNG P0 (arr_len (ic_outbuf c))); [apply fpsh_of; [lia | exact SP] | lia | lia | lia] | unfold sep, cells in *; first [ intros; lia | lia ] ] ].
  1: first [ unfold cells; intros; lia | first [ apply fpsh_of; [lia | assumption] | apply (rng_sub RNG P0 (arr_len (ic_outbuf c))); [exact RP | lia | lia] | apply (fpsh_sub RNG P0 (arr_len (ic_outbuf c))); [apply fpsh_of; [lia | exact SP] | lia | lia | lia] | unfold sep, cells in *; first [ intros; lia | lia ] ] ].
Qed.
Lemma FPOST_bkA_snowin : forall segs LFX DFX mem sp c r ZP S I0 P0 m' s' c' r',
  FPOST_bkA segs LFX DFX mem sp c r ZP S I0 P0 m' (mkW (snowin s') c' r') ->
  FPOST_bkA segs LFX DFX mem sp c r ZP S I0 P0 m' (mkW s' c' r').
Proof using. intros segs LFX DFX mem sp c r ZP S I0 P0 m' s' c' r' H. exact H. Qed.
Theorem inflate_fast_bk_spec6a_ok : forall RNG, inflate_fast_bk_spec6a RNG.
Proof using.
  intros RNG. unfold inflate_fast_bk_spec6a, inflate_fast_bk_spec_atA.
  intros mem sp ra s c r ZP S I0 P0 regs B HSB HshS HshZ HshI HshP HshL HshD Hr_f Hr_Z Hr_S Hr_I Hr_P Hr_L Hr_D
         Rf RZ RS RI RP RL RD Rimg SZ SS SI SP SL SD Hir H1 H2 H10 H11 Hok.
  pose proof (iff_pre_of_bkA RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B Rf RZ RS RI RP RL RD Rimg SZ SS SI SP SL SD) as C0.
  assert (A : ffshA s6a_segs mem sp ZP S I0 P0 P0 (arr_len (ic_input c)) (arr_len (ic_outbuf c))
                (arr_len (is_window (snowin s))) IB_LENFIX IB_DISTFIX).
  { pose proof (iba_P0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B) as HP. pose proof (iba_r_out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B) as HO.
    cbn [snowin iset_window is_window arr_len arr_make arr_init fst].
    constructor; try assumption.
    - intros Hn. lia.
    - unfold amem_rng in Hr_P |- *. lia. }
  change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6B.IfBkRun.ff_ok_bk s c r = true) in Hok. rewrite <- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6B.IfBkSpec.ff_ok_bk_snowin in Hok.
  symex_pc_lit. change (seg_rom s6a_segs) with s6a_rom.
  destruct (inflate_fast_bk_correctA C0 A HSB regs H1 H2 H10 H11 Hir Hok) as (R & m' & Hms & H2' & Hk & HP').
  exists R, m'. split; [exact Hms|]. split; [exact H2'|]. split; [exact Hk|].
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6B.IfBkSpec.inflate_fast_bk_snowin in HP'. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6B.IfBkSpec.inflate_fast_bk_eta.
  exact (FPOST_bkA_snowin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP').
Qed.
End FXG.
