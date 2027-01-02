(*            (shared C5               , rules                ):                                 ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                1 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(* BOTH (                 ,           's        Q1 of                                       ): the slide of the both
   fill_window as ONE run, slide_runA, from the loop head f + 0x14c to the join with the no-slide path f + 0x404.
   A new small text: on ASan slide_runA closes D6A/FillWinF6aS.v (                    ,                   , replayed
   in the footprint form by                   ); that lemma is the template here. On the both the pieces live in two
   texts, so the composition stands on both:
   - Both/D6A/FillWinF6aB (            ): h_slideA (f + 0x14c -> the __asan_memcpy call, more spilled to FWX's slot),
     slide_copyA (the copy, back at f + 0x200), sl2A (match_start, strstart, block_start -= ws, insert clipped, the
     head loop's set-up, f + 0x200 -> f + 0x2fc);
   - Both/D6A/FillWinF6aS (mine): hl_loopA (slide_hash's two loops, f + 0x2fc -> f + 0x34c and f + 0x38c ->
     f + 0x3dc), sl3A (f + 0x34c -> f + 0x38c), hsxA (slid = 1 and more += wsize, f + 0x3dc -> f + 0x404).
   The stops are the pieces' own (each re-read on                                           e786d02d, fill_window =
   f_fill_window+0x0, by its text's author); this text runs no instruction of its own.
   ONE premise more than the ASan lemma: - 2 ^ 62 <= block_start < 2 ^ 62. It is sl2A's (UBSan's signed check on
   block_start - ws, f_fill_window+0x250 `ld a3,0(a0)` .. f_fill_window+0x260 `bne a4,a3,f_fill_window+0xa74`, l.97413-     ), passed up: fw_wf bounds
   strstart, lookahead, insert and match_start, not block_start.
   The lemmas of other sections are taken with their section hypotheses fed from this section's (feed), so a proof
   change in a piece that moves the set of hypotheses it uses does not break this text. *)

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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrApi6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWin6aA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWinF6aK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWinF6aB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWinF6aS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   (*               #[local], the     's        zify-flag        *)
Unset Lia Cache. Unset Nia Cache.

(* a lemma of another section, H, with its leading section hypotheses (non-dependent premises that are propositions)
   taken from the context; it stops at the lemma's own first binder *)
Local Ltac feed H :=
  repeat lazymatch type of H with
         | ?A -> ?B =>
             lazymatch type of A with Prop => idtac end;
             let h := fresh "h" in assert (h : A) by first [assumption | lia]; specialize (H h); clear h
         end.

(* the goal as one conjunct of H (a right-nested conjunction, behind definitions or not) *)
Local Ltac conj_get H :=
  let T := type of H in
  let T' := eval hnf in T in
  lazymatch T' with
  | ?A /\ ?B => first [ exact (proj1 (H : A /\ B)) | let H' := constr:(proj2 (H : A /\ B)) in conj_get H' ]
  | _ => exact H
  end.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (zp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zs_ptrs) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.
Variable ROM : (word -> option byte) -> Prop.
Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Hypothesis Hret : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok ra.
Hypothesis HFW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.fw_pre OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_STK mem S sp p zp ds.
Hypothesis HF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aK.FWF RNG S sp p zp ds.
Hypothesis HD2 : 2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p.
Hypothesis PV2 : 2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.rom_local6a ROM.
Hypothesis HUB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.ub_pre S p zp.
Hypothesis HSHW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.SHW S p zp ds sp mem.
Hypothesis HAM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FWAM S p zp ds sp.
Hypothesis AMEMCPY : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeFk6a.asan_memcpy_run6aFk.
(* UBSan's nonzero window (TrApi6a.UBT), as FillWinF6aB carries it *)
Hypothesis HUBT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.UBT S p.

Local Abbreviation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p).
Local Abbreviation PV := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p).
Local Abbreviation HD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p).
Local Abbreviation strm := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p).
Local Abbreviation INP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zp_in zp).
Local Abbreviation ws := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size ds).
Local Abbreviation hs := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_size ds).
Local Abbreviation LF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LF S sp p ds).
Hypothesis HLFimg : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges LF x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI -> False.
Local Abbreviation RI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.RI mem S sp p zp ds ra regs0 ROM).
Local Abbreviation CSTL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL ds).
Local Abbreviation LREGSA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSA S sp).
Local Abbreviation LREGSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSP S sp).
Local Abbreviation FWX := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FWX sp).
Local Abbreviation moreof := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aB.moreof ds).
Local Abbreviation slide_fields := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.slide_fields ds).

Local Ltac open_fw := open_fwpre HFW;
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *.

(* what the slide may change (both): h_slideA's [1; 9; 10; 11; 12; 13; 15; 18; 20; 21; 22], __asan_memcpy's
   Callee6a.asan_mem_clob [5; 6; 7; 10 .. 17; 28 .. 31], sl2A's [1; 9; 10 .. 16], the loops' and sl3A's
   [10; 12; 13; 14; 15], hsxA's [10; 11; 12; 15] *)
Definition slide_clobA : list reg :=
  [1; 5; 6; 7; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 20; 21; 22; 28; 29; 30; 31]%bv.

(** the slide (both), from the loop head f + 0x14c to the join with the no-slide path f + 0x404 (U's slide_run):
    the pass registers are back (LREGSP), more is in its frame slot (FWX) and a5 = wsize + more *)
Lemma slide_runA : forall regs m s,
  RI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> CSTL s -> LREGSA regs ->
  ws + (ws - 262) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s -> - 2 ^ 62 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start s < 2 ^ 62 ->
  let n := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s - ws in
  let s5 := slide_fields (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_window s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_blit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) 0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) ws n)) in
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x14c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x404)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ RI m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.slide_hash s5) /\ CSTL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.slide_hash s5) /\ FWX m' (moreof s) /\ LREGSP R
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ws + moreof s)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r slide_clobA = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using AMEMCPY HAM HD2 HF HFW HLFimg HSHW HUB HUBT PV2 ROM_local.
  intros regs m s HRI HW HK HL Hsl Hbs n s5.
  (* the pieces, with their section hypotheses fed *)
  pose proof (FillWinF6aB.h_slideA mem S sp p zp ds ra regs0 ROM RNG) as HSL. feed HSL.
  pose proof (FillWinF6aB.slide_copyA mem S sp p zp ds ra regs0 ROM RNG) as HCP. feed HCP.
  pose proof (FillWinF6aB.sl2A mem S sp p zp ds ra regs0 ROM RNG) as HS2. feed HS2.
  pose proof (FillWinF6aS.sl3A mem S sp p zp ds ra regs0 ROM RNG) as SL3. feed SL3.
  pose proof (FillWinF6aS.hsxA mem S sp p zp ds ra regs0 ROM RNG) as HSX. feed HSX.
  pose proof (FillWin6aA.SHW_RI mem S sp p zp ds ra regs0 ROM) as SHWRI. feed SHWRI.
  pose proof (FillWin6aA.RI_updHD mem S sp p zp ds ra regs0 ROM) as UHD. feed UHD.
  pose proof (FillWin6aA.RI_updPV mem S sp p zp ds ra regs0 ROM) as UPV. feed UPV.
  pose proof (FillWin6aA.shv_shm mem S sp p zp ds) as SHV. feed SHV.
  open_fw. open_wf HW.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  pose proof (fwf_facts _ _ _ _ _ _ _ HFW HF) as FF.
  assert (FHD : rng RNG HD (2 * hs)) by conj_get FF.
  assert (FPV : rng RNG PV (2 * ws)) by conj_get FF.
  assert (FHDd : rng RNG (HD / 2 ^ 3 + 2147450880) ((HD + 2 * hs - 1) / 2 ^ 3 - HD / 2 ^ 3 + 1)) by conj_get FF.
  assert (FPVd : rng RNG (PV / 2 ^ 3 + 2147450880) ((PV + 2 * ws - 1) / 2 ^ 3 - PV / 2 ^ 3 + 1)) by conj_get FF.
  assert (AMH : amem_rng HD (2 * hs)) by conj_get HAM.
  assert (AMP : amem_rng PV (2 * ws)) by conj_get HAM.
  assert (HBH : 2 <= HD /\ HD < 2 ^ 63) by lia.
  assert (HBP : 2 <= PV /\ PV < 2 ^ 63) by lia.
  pose proof (FillWinF6aS.hl_loopA ws) as HLH. feed HLH. specialize (HLH HD). feed HLH. specialize (HLH RNG).
  pose proof (FillWinF6aS.hl_loopA ws) as HLP. feed HLP. specialize (HLP PV). feed HLP. specialize (HLP RNG).
  (* the loop head, the copy, the field updates *)
  destruct (HSL regs m s HRI HW HK HL Hsl)
    as (R1 & m1 & Hms1 & HRI1 & HX1 & HL1 & A1 & A10 & A11 & A12 & Hfr1).
  destruct (HCP R1 m1 s n (moreof s) HRI1 HW HK HX1 HL1 A1 A10 A11 A12 ltac:(lia))
    as (R2 & m2 & Hms2 & HRI2 & HK2 & HX2 & HL2 & Hfr2).
  set (s1 := set_window s (arr_blit (ds_window s) 0 (ds_window s) ws n)) in *.
  destruct (HS2 R2 m2 s1 (moreof s) HRI2 HK2 HX2 HL2
              ltac:(subst s1; dsred; lia) ltac:(subst s1; dsred; lia) ltac:(subst s1; dsred; lia)
              ltac:(subst s1; dsred; lia))
    as (R3 & m3 & Hms3 & HRI3 & HK3 & HX3 & HL3 & B10 & B13 & B12 & B11 & Hfr3).
  fold s5 in HRI3, HK3.
  (* slide_hash's head loop *)
  pose proof HRI3 as (Hz3 & _ & _ & _ & _ & _ & _ & MH3 & _).
  destruct Hz3 as (_ & _ & _ & Hh3 & _). unfold dsl_headA in Hh3.
  pose proof HK3 as (_ & _ & Khl3 & _). rewrite Khl3 in Hh3.
  pose proof (SHWRI _ _ HRI3) as SW3.
  assert (SSH3 : shz0 s6a_segs m3 HD (2 * hs)) by conj_get SW3.
  assert (Hhb : forall i, 0 <= i < hs -> 0 <= arr_get (ds_head s5) i < 65536).
  { intros i Hi. replace (ds_head s5) with (ds_head s). apply (wf_hb _ _ _ HW). exact Hi.
    subst s5 s1. unfold FillWin6aA.slide_fields. destruct (_ <? _); reflexivity. }
  pose proof HL3 as (((Q2 & Q8 & _ & _ & Q23 & _) & _) & _).
  destruct (HLH true (Z.to_nat hs) R3 m3 (arr_get (ds_head s5)) hs hs ltac:(lia) ltac:(lia) ltac:(lia)
              Hh3 Hhb MH3 SSH3 AMH FHD FHDd B10 B13 B12 B11 Q23 Q8)
    as (R4 & m4 & Hms4 & Hc4 & Hag4 & Hgr4 & Hfr4).
  cbn [FillWinF6aS.hlPCA FillWinF6aS.hlPCXA] in Hms4.
  set (h' := slide_hash_loop (Z.to_nat hs) (ds_head s5) hs ws).
  assert (Hlh' : arr_len h' = hs) by (subst h'; rewrite slide_hash_loop_len; exact Khl3).
  assert (HRI4 : RI m4 (set_head s5 h')).
  { eapply (UHD m3 m4 s5 h' HRI3 HK3 Hag4 Hgr4 Hlh').
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc4).
    intros i Hi. cbn beta. subst h'.
    rewrite (slide_hash_loop_get (Z.to_nat hs) (ds_head s5) ws i hs) by lia.
    destruct (Z.leb_spec 0 i), (Z.ltb_spec i hs); cbn [andb]; try lia.
    exact (SHV _ (Hhb i ltac:(lia))). }
  assert (HK4 : CSTL (set_head s5 h')) by (eapply FillWin6aA.CSTL_set_head; [exact HK3 | exact Hlh']).
  assert (HL4 : LREGSP R4) by (eapply FillWin6aA.LREGSP_via; [exact HL3 | exact Hfr4 | reflexivity]).
  assert (HX4 : FWX m4 (moreof s)).
  { apart_of HFW 0%nat 4%nat.
    eapply FillWin6aA.FWX_agree; [exact HX3 | exact Hag4 | | lia]. intros x Hx [Hin|[]]. lia. }
  (* to the prev loop *)
  destruct (SL3 R4 m4 (set_head s5 h') HRI4 HK4 HL4 ltac:(rewrite (Hfr4 11%bv eq_refl); exact B11))
    as (R5 & Hms5 & HL5 & C10 & C12 & C13 & C11 & Hfr5).
  pose proof HRI4 as (Hz4 & _ & _ & _ & _ & _ & MP4 & _).
  destruct Hz4 as (_ & _ & Hp4 & _). unfold dsl_prevA in Hp4. cbn [ds_prev set_head] in Hp4.
  pose proof HK3 as (_ & Kpl3 & _). rewrite Kpl3 in Hp4.
  pose proof (SHWRI _ _ HRI4) as SW4.
  assert (SSP4 : shz0 s6a_segs m4 PV (2 * ws)) by conj_get SW4.
  assert (Hpb : forall i, 0 <= i < ws -> 0 <= arr_get (ds_prev s5) i < 65536).
  { intros i Hi. replace (ds_prev s5) with (ds_prev s). apply (wf_pb _ _ _ HW). exact Hi.
    subst s5 s1. unfold FillWin6aA.slide_fields. destruct (_ <? _); reflexivity. }
  pose proof HL5 as (((Q2' & Q8' & _ & _ & Q23' & _) & _) & _).
  destruct (HLP false (Z.to_nat ws) R5 m4 (arr_get (ds_prev s5)) ws ws ltac:(lia) ltac:(lia) ltac:(lia)
              Hp4 Hpb MP4 SSP4 AMP FPV FPVd C10 C12 C13 C11 Q23' Q8')
    as (R6 & m6 & Hms6 & Hc6 & Hag6 & Hgr6 & Hfr6).
  cbn [FillWinF6aS.hlPCA FillWinF6aS.hlPCXA] in Hms6.
  set (pv' := slide_hash_loop (Z.to_nat ws) (ds_prev s5) ws ws).
  assert (Hlp' : arr_len pv' = ws) by (subst pv'; rewrite slide_hash_loop_len; exact Kpl3).
  assert (HRI6 : RI m6 (set_prev (set_head s5 h') pv')).
  { eapply (UPV m4 m6 (set_head s5 h') pv' HRI4 HK4 Hag6 Hgr6 Hlp').
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc6).
    intros i Hi. cbn beta. subst pv'.
    rewrite (slide_hash_loop_get (Z.to_nat ws) (ds_prev s5) ws i ws) by lia.
    destruct (Z.leb_spec 0 i), (Z.ltb_spec i ws); cbn [andb]; try lia.
    exact (SHV _ (Hpb i ltac:(lia))). }
  assert (HK6 : CSTL (set_prev (set_head s5 h') pv'))
    by (eapply FillWin6aA.CSTL_set_prev; [exact HK4 | exact Hlp']).
  assert (HL6 : LREGSP R6) by (eapply FillWin6aA.LREGSP_via; [exact HL5 | exact Hfr6 | reflexivity]).
  assert (HX6 : FWX m6 (moreof s)).
  { apart_of HFW 0%nat 3%nat.
    eapply FillWin6aA.FWX_agree; [exact HX4 | exact Hag6 | | lia]. intros x Hx [Hin|[]]. lia. }
  (* zlib 1.4: slid = 1; then more += wsize *)
  destruct (HSX R6 m6 (set_prev (set_head s5 h') pv') (moreof s) HRI6 HK6 HX6 HL6
              ltac:(unfold FillWinF6aB.moreof; lia))
    as (R7 & m7 & Hms7 & HRI7 & HX7 & HL7 & D15 & Hfr7).
  exists R7, m7.
  split.
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
    eapply mstepsF_trans; [exact Hms4|]. eapply mstepsF_trans; [exact Hms5|].
    eapply mstepsF_trans; [exact Hms6 | exact Hms7]. }
  assert (Es : slide_hash s5 = set_slid (set_prev (set_head s5 h') pv') 1).
  { unfold slide_hash. subst h' pv'.
    replace (ds_w_size s5) with ws by (symmetry; exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 HK3))))))).
    replace (ds_hash_size s5) with hs by (symmetry; exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HK3))))))).
    reflexivity. }
  rewrite Es. split; [exact HRI7|]. split; [apply FillWin6aA.CSTL_slid; exact HK6|].
  split; [exact HX7|]. split; [exact HL7|]. split; [exact D15|].
  intros r Hr.
  rewrite (Hfr7 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr6 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr5 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr4 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

End Walk.
End FXG.
