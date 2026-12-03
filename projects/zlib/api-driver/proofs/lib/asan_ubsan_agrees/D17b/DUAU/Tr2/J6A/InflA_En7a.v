(*                      (                  ; the     's        rule (b)): 2 Section lemma(s) pinned with `Proof using`, the exact lists Rocq's Suggest Proof Using reported for the current proofs (      round zsug1). *)
(*                       Both-route DECIMAL check (                   rule):                                      (image upper bounds included) over this text: 0 hits, so no 11-15 image / shadow / .got value remains. *)
(*                      (                   ,     , proof text only, no statement line changed): {'AMF': 1, 'SWEEP': 1}; AMF / SWEEP / DPC carry          's      edits of the placed ASan r2 twin (cleared-context lia first, the old
   tactic as the last alternative; the sweep as do 15 x3 + repeat); SAVED = ia_saved's sweep as do 5 x2 + repeat. *)
(*                      (                          helper;                      ;            row): AU twin by the 11-15 Both
   route (port_r4 +            , retarget_r5 +            ;                          ,                   ), then                 
   (REVIEW decisions / fixed-table aliases / AddrAUo struct names / comment addresses): {}. Dis compare AU r2 vs 17b Both:
   EQUAL up to addresses (                   ,          ; data objects EQUAL). *)
(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b2 (                ), seat of             ,             the both image's edition of                  (ASan text md5         , first 8), a hand twin: the entry composed on the both image. BARE heads (the ASan text's spelling). ia_entry is RE-STATED and its proof re-made over the both parts (                    .. En4a, InflDisp6a): flush comes in x19; after stack_malloc the frame NF is in x27 and the fake frame FK in x1; part 2 stores eleven frame cells and part 4 fifty-two; the dispatch stores frame 512 only. The conclusion is the both InflCtx6a.ENTRYA spelled out: LMEMA, LREGA_arm, the cell FA + 512 = (S + 108) >> 3 and t4 (x29) = (S + 56) >> 3 (the ASan text: two cells, FA + 488 and FA + 504). lmemA_of_cmemA takes the fifth VAR cell (left, frame 496). cm_cells and s_entryM_cases are the ASan text's, word for word. *)
(* inflate() on ASan, G0 (g-residue,           ): the entry composed, from __asan_stack_malloc_0's return (en_SMRET,
   a0 = the fake frame or 0) to the first arm (pca_arm of s_entryM's mode): InflA_En1a's ia_en_fake / ia_en_real,
   InflA_En2a's ia_en2, InflA_En3a's ia_en3_t / ia_en3_n, InflA_En4a's ia_en4 and InflDisp6a's ia_disp, with CMEMA
   carried across every step (InflA_En6a's cmA_step, InflA_En5a's cmemA_mode) and LMEMA made at the end
   (lmemA_of_cmemA). The frame's pieces: hbuf's frame NF is the fake frame FK, or FA - 64 with FK = 0; the callees'
   sp CSP is FA, or FA - 64. The prologue up to the call is InflA_En1a's ia_en0; the call is stack_malloc's
   contract (the whole call, G6). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate InflateInvApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflDisp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_En1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_En2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_En3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_En4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_En5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_En6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma s_entryM_cases : forall s,
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPE /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvApi.s_entryM s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode s OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPEDO) \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPE /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvApi.s_entryM s = s).
Proof.
  intros s. unfold s_entryM. destruct (Z.eqb_spec (is_mode s) TYPE) as [E|E]; [left | right]; split; auto.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Entry.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation R0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_R0 v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation WB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v). Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v).
  Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FK := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_FK v). Local Abbreviation ZA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_fa v). Local Abbreviation ZF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ff v).
  Local Abbreviation flush := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_flush v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).
  Local Abbreviation CS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK).

  (** the cells the entry reads, from CMEMA (the icall at the call's start) *)
  Lemma cm_cells : forall s c M, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.CMEMA v s c M ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_in c = 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_in c = NI - 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c = NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ZP 8 (I0 + 4) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (ZP + 8) 4 (NI - 4) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (ZP + 24) 8 P0
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (ZP + 32) 4 NO /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (ZP + 56) 8 S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (ZP + 64) 8 ZA
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (ZP + 72) 8 ZF /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 8 ZP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 8) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 96) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_hold s) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 104) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_bits s)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ZP 112 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176.
  Proof using.
    intros s c M HM Hni Hno Hai Hao.
    pose proof (cm_zs _ _ _ _ HM) as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & _ & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
    pose proof (cm_sc _ _ _ _ HM) as Sc. pose proof (cm_sh _ _ _ _ HM) as (ZS & ZZ & _).
    rewrite Hni, Z.add_0_r in Z0. rewrite Hai in Z8. rewrite Hno, Z.add_0_r in Z24. rewrite Hao in Z32.
    pose proof (isl_strm _ _ _ _ _ _ _ Sc) as K0. rewrite Z.add_0_r in K0.
    pose proof (isl_mode _ _ _ _ _ _ _ Sc) as K8. pose proof (isl_hold _ _ _ _ _ _ _ Sc) as K80.
    pose proof (isl_bits _ _ _ _ _ _ _ Sc) as K88.
    exact (conj Z0 (conj Z8 (conj Z24 (conj Z32 (conj Z56 (conj Z64 (conj Z72 (conj K0 (conj K8 (conj K80 (conj K88 (conj ZZ ZS)))))))))))).
  Qed.

  Local Ltac base C :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4); pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_NF v C) as (CN1 & CN2 & CN3);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_CSP v C) as (CC1 & CC2 & CC3); pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_ZP v C) as (CZ1 & CZ2 & CZ3);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_S v C) as (CS1 & CS2 & CS3); pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_I0 v C) as (CI1 & CI2 & CI3);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_P0 v C) as (CP1 & CP2 & CP3); pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_flush v C) as Cfl;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_hooks v C) as (Ch1 & Ch2 & Ch3); pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_FK v C) as CFK;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflMem6a.fa_ofA_bounds sp) as (Fa1 & Fa2); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SAVE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_NFR, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK in *.

  Local Ltac hide H := let T := type of H in change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd T) in H.
  (* membership in a slot list by walking it *)
  Local Ltac inl := cbn [In]; repeat (first [left; reflexivity | right]).

  (* b2, both image: flush in s3 (x19, InflA_En1a.ia_en0); the conclusion is InflCtx6a.ENTRYA's parts: the dispatch
     stores frame 512 and leaves t4 = (S + 56) >> 3 *)
  Lemma ia_entry : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (R : bvmap 5 word)
                          (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.CMEMA v s c M ->
    (forall r o, In (r, o) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_saved -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SAVE + o) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 (Z_to_bv 5 r)))) ->
    (forall x : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF <= bv_unsigned x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF + 8 -> M x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ZP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FK -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 4 ->
    (FK = 0 /\ NF = FA - 64 /\ CSP = FA - 64 \/ 0 < FK /\ NF = FK /\ CSP = FA) ->
    0 < ZA -> 0 < ZF -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HEAD <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.MEM -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_hold s < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_bits s < 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_in c = 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_in c = NI - 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c = NO ->
    exists R' M',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En1a.en_SMRET) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvApi.s_entryM s)))) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c) M' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LREGA_arm v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c) R' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (FA + 512) 8 (Z.shiftr (S + 108) 3)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (S + 56) 3)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En6a.en_F v ++ [(S + 8, 4)]) M M' /\ (forall x, M x <> None -> M' x <> None).
  Proof using.
    intros RNG s c R M C FP HM Csv WSH G2 G8 G9 G18 G19 G25 G10 G3 G4 HK HZA HZF Hm Hhold Hbits Hni Hno Hai Hao.
    base C.
    assert (Hput : 0 <= ic_next_out c <= NO) by lia.
    (* the separations the walks take (b2: the frame's slots reach FA + 568) *)
    assert (DZF : ZP + 112 <= FA \/ FA + 568 <= ZP).
    { pose proof (apart_of_forall ZP 112 FA sp ltac:(lia) ltac:(lia)
                    (fun x Hx => proj1 (proj2 (ia_d_sZ v C x Hx)))) as K. lia. }
    assert (DSF : S + 7176 <= FA \/ FA + 568 <= S).
    { pose proof (apart_of_forall S 7176 FA sp ltac:(lia) ltac:(lia)
                    (fun x Hx => proj1 (proj2 (ia_d_sS v C x Hx)))) as K. lia. }
    assert (DZS : ZP + 112 <= S \/ S + 7176 <= ZP) by (pose proof (ia_d_ZS v C) as K; unfold sep in K; lia).
    assert (DNF : NF + 64 <= FA \/ FA + 568 <= NF) by (pose proof (ia_d_fN v C) as K; unfold IA_NFR in K; lia).
    assert (DNZ : NF + 64 <= ZP \/ ZP + 112 <= NF).
    { pose proof (apart_of_forall ZP 112 NF (NF + IA_NFR) ltac:(lia) ltac:(unfold IA_NFR; lia)
                    (fun x Hx => proj2 (proj2 (ia_d_sZ v C x Hx)))) as K. unfold IA_NFR in K. lia. }
    assert (DNS : NF + 64 <= S \/ S + 7176 <= NF).
    { pose proof (apart_of_forall S 7176 NF (NF + IA_NFR) ltac:(lia) ltac:(unfold IA_NFR; lia)
                    (fun x Hx => proj2 (proj2 (ia_d_sS v C x Hx)))) as K. unfold IA_NFR in K. lia. }
    assert (DCF : CSP <= FA \/ sp <= CSP - 16384) by (pose proof (ia_d_fC v C) as K; unfold IA_CSTK in K; lia).
    assert (DSF' : S + 7176 <= FA \/ sp <= S).
    { exact (apart_of_forall S 7176 FA sp ltac:(lia) ltac:(lia) (fun x Hx => proj1 (proj2 (ia_d_sS v C x Hx)))). }
    assert (DNF' : NF + 64 <= FA \/ sp <= NF) by (pose proof (ia_d_fN v C) as K; unfold IA_NFR in K; lia).
    assert (AmF5 : amem_rng FA 568) by (first [ (clear - Am_F Fa1; unfold amem_rng in *; lia) | (clear - AmFr Fa1; unfold amem_rng in *; lia) | (unfold amem_rng in *; lia) ]).
    assert (HSa8 : S mod 8 = 0) by (clear - CS3; Z.div_mod_to_equations; lia).
    assert (HZPa8 : ZP mod 8 = 0) by (clear - CZ3; Z.div_mod_to_equations; lia).
    (* the footprint *)
    pose proof (fa_obj v RNG FP) as FO.
    assert (Rfr : rng RNG FA (sp - FA)) by (apply FO; left; reflexivity).
    assert (Rn : rng RNG NF 64) by (apply FO; right; left; reflexivity).
    assert (Rz : rng RNG ZP 112) by (apply FO; right; right; left; reflexivity).
    assert (Rs : rng RNG S 7176) by (apply FO; right; right; right; left; reflexivity).
    assert (Rcs : rng RNG (CSP - 16384) 16384) by (apply FO; right; right; right; right; left; reflexivity).
    assert (Rf5 : rng RNG FA 568) by (eapply rng_sub; [exact Rfr | lia | lia]).
    assert (Rf2 : rng RNG FA 544) by (eapply rng_sub; [exact Rfr | lia | lia]).
    pose proof (fa_img v RNG FP) as Rimg.
    assert (Rns : rng RNG (NF / 2 ^ 3 + 2147450880) 8).
    { pose proof (sh_rng_div RNG NF IA_NFR (fa_sh v RNG FP NF IA_NFR (or_introl (or_intror (or_introl eq_refl)))))
        as H. unfold shlo, shln, IA_NFR in H.
      replace ((NF + 64 - 1) / 2 ^ 3 - NF / 2 ^ 3 + 1) with 8 in H; [exact H|].
      clear - CN3. Z.div_mod_to_equations. lia. }
    assert (Rzsh : rng RNG (ZP / 2 ^ 3 + 2147450880) 14).
    { pose proof (sh_rng_div RNG ZP 112 (fa_sh v RNG FP ZP 112
                    (or_introl (or_intror (or_intror (or_introl eq_refl)))))) as H. unfold shlo, shln in H.
      replace ((ZP + 112 - 1) / 2 ^ 3 - ZP / 2 ^ 3 + 1) with 14 in H; [exact H|].
      clear - CZ3. Z.div_mod_to_equations. lia. }
    assert (Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897).
    { pose proof (sh_rng_div RNG S 7176 (fa_sh v RNG FP S 7176
                    (or_introl (or_intror (or_intror (or_intror (or_introl eq_refl))))))) as H. unfold shlo, shln in H.
      replace ((S + 7176 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1) with 897 in H; [exact H|].
      clear - CS3. Z.div_mod_to_equations. lia. }
    hide DZF; hide DSF; hide DZS; hide DNF; hide DNZ; hide DNS; hide DCF.
    (** H: stack_malloc's frame or the real stack; s11 = NF, sp = CSP, ra = FK *)
    assert (H1 : exists R1 MH, mstepsF s6a_segs RNG (mkst R (zw en_SMRET) M s6a_rom) (mkst R1 (zw en_H) MH s6a_rom)
               /\ getr R1 27 = zw NF /\ getr R1 2 = zw CSP /\ getr R1 1 = zw FK
               /\ (forall q, reg_in q [1; 2; 11; 27]%bv = false -> getr R1 q = getr R q)
               /\ agree_out [(CSP - IA_CSTK, IA_CSTK)] M MH /\ (forall x, M x <> None -> MH x <> None)).
    { destruct HK as [(EK & EN & EC) | (EK & EN & EC)].
      - assert (W4 : forall x : word, FA - 4096 <= bv_unsigned x < FA - 4088 -> M x <> None).
        { intros x Hx. apply (cm_map_cs _ _ _ _ HM). unfold IA_CSTK. lia. }
        assert (R4 : rng RNG (FA - 4096) 8) by (eapply rng_sub; [exact Rcs | lia | lia]).
        destruct (ia_en_real M R FA RNG G2 ltac:(rewrite G10, EK; reflexivity) ltac:(lia) Fa2 W4 R4)
          as (R1 & MS & A27 & A2 & A10 & A1 & Fr).
        exists R1, (wbytes M (zw (FA - 4096)) (Z_to_le_bytes 8 0)). split; [exact MS|].
        split; [rewrite A27, EN; reflexivity|]. split; [rewrite A2, EC; reflexivity|].
        split; [rewrite A1, EK; reflexivity|]. split; [exact Fr|]. split.
        + apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; lia |].
          rewrite length_Z_to_le_bytes'. apply sub_franges_here; unfold IA_CSTK; lia.
        + intros x Hx. apply wbytes_grows. exact Hx.
      - destruct (ia_en_fake M R FK RNG G10 ltac:(lia)) as (R1 & MS & A27 & A1 & Fr).
        exists R1, M. split; [exact MS|]. split; [rewrite A27, EN; reflexivity|].
        split; [rewrite (Fr 2%bv eq_refl), G2, EC; reflexivity|]. split; [exact A1|].
        split; [intros q Hq; apply Fr; eapply reg_in_sub; [| exact Hq]; reflexivity|].
        split; [apply agree_out_refl | intros x Hx; exact Hx]. }
    destruct H1 as (R1 & MH & MS1 & A27 & A2 & A1 & Fr1 & AG1 & GR1).
    assert (WSH1 : forall x : word, shadow_of NF <= bv_unsigned x < shadow_of NF + 8 -> MH x <> None)
      by (intros x Hx; apply GR1, WSH, Hx).
    assert (HMH : CMEMA v s c MH).
    { apply (cmA_step v s c M MH _ C HM AG1); [| exact GR1 | exact WSH | exact Hput].
      intros x Hx. cbn [in_franges] in Hx. destruct Hx as [Hx|[]]. unfold en_F. cbn [in_franges].
      right; right; right; left. exact Hx. }
    (** T: the header, hbuf's shadow, the checks, and the eleven frame cells of the both part 2 *)
    destruct (cm_cells s c MH HMH Hni Hno Hai Hao)
      as (D0 & D8 & D24 & D32 & D56 & D64 & D72 & DS0 & DS8 & DS80 & DS88 & DZZ & DZS').
    destruct (ia_en2 MH R1 FA NF ZP S ZA ZF (is_mode s) P0 (I0 + 4) flush RNG
                ltac:(rewrite (Fr1 9%bv eq_refl); exact G9) A27 ltac:(rewrite (Fr1 18%bv eq_refl); exact G18)
                ltac:(rewrite (Fr1 21%bv eq_refl); exact G25) ltac:(rewrite (Fr1 19%bv eq_refl); exact G19) Cfl
                ltac:(lia) ltac:(lia) ltac:(unfold amem_rng, SHB in Am_Z; lia)
                ltac:(unfold amem_rng, SHB in Am_S; lia) HZPa8 HSa8 ltac:(lia) ltac:(lia)
                ltac:(unfold MEM, SYNC in *; lia)
                ltac:(lia) ltac:(lia) DZF DSF DZS DNF DNZ DNS AmF5 Am_N Am_Z Am_S DZZ DZS' D64 D72 D56 DS0 DS8 D24 D0
                ltac:(intros x Hx; apply (cm_map_f _ _ _ _ HMH); lia) (cm_map_N _ _ _ _ HMH) WSH1
                Rf5 Rn Rns Rz Rs Rzsh Rsh)
      as (R2 & MT & MS2 & B24 & B26 & B17 & B14 & B16 & B15 & B11 & B10 & B13 & Fr2 & AG2
          & GR2 & K560 & K488 & K416 & K464 & K536 & K304 & K392 & K312 & K368 & K360 & K504 & KN0 & KN8 & KN16 & Shb).
    assert (WSH2 : forall x : word, shadow_of NF <= bv_unsigned x < shadow_of NF + 8 -> MT x <> None)
      by (intros x Hx; apply GR2, WSH1, Hx).
    assert (HMT : CMEMA v s c MT).
    { apply (cmA_step v s c MH MT _ C HMH AG2); [| exact GR2 | exact WSH1 | exact Hput].
      intros x Hx. cbn [in_franges] in Hx. unfold en_F. cbn [in_franges]. unfold IA_NFR.
      repeat (destruct Hx as [Hx|Hx]; [first [left; lia | right; left; lia | right; right; left; exact Hx]|]).
      contradiction. }
    assert (E9 : getr R2 9 = zw FA) by (rewrite (Fr2 9%bv eq_refl), (Fr1 9%bv eq_refl); exact G9).
    (** C: TYPE -> TYPEDO *)
    assert (H3 : exists R3 MC, mstepsF s6a_segs RNG (mkst R2 (zw en_T) MT s6a_rom) (mkst R3 (zw en_C) MC s6a_rom)
               /\ (forall q, reg_in q [10; 11]%bv = false -> getr R3 q = getr R2 q)
               /\ CMEMA v (s_entryM s) c MC /\ agree_out [(S + 8, 4)] MT MC /\ (forall x, MT x <> None -> MC x <> None)).
    { pose proof (cm_sh _ _ _ _ HMT) as (ZST & _).
      destruct (s_entryM_cases s) as [(ET & Es) | (NT & Es)]; rewrite Es.
      - destruct (ia_en3_t MT R2 FA S (is_mode s) RNG E9 B15 B11 B13 ltac:(lia) ltac:(unfold amem_rng, SHB in Am_S; lia)
                    ltac:(unfold MEM, SYNC in *; lia) DSF ZST K504 K488
                    ltac:(intros x Hx; apply (cm_map_S _ _ _ _ HMT); lia) Rf5 Rs Rsh ET) as (R3 & MS & Fr).
        exists R3, (wbytes MT (zw (S + 8)) (Z_to_le_bytes 4 TYPEDO)). split; [exact MS|]. split; [exact Fr|].
        split; [exact (cmemA_mode v s c MT TYPEDO C HMT Hput)|]. split.
        + apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; lia |].
          rewrite length_Z_to_le_bytes'. apply sub_franges_here; lia.
        + intros x Hx. apply wbytes_grows. exact Hx.
      - destruct (ia_en3_n MT R2 S (is_mode s) RNG B11 B13 ltac:(unfold MEM, SYNC in *; lia) NT) as (R3 & MS & Fr).
        exists R3, MT. split; [exact MS|]. split; [intros q _; apply Fr|]. split; [exact HMT|].
        split; [apply agree_out_refl | intros x Hx; exact Hx]. }
    destruct H3 as (R3 & MC & MS3 & Fr3 & HMC & AG3 & GR3).
    assert (WSH3 : forall x : word, shadow_of NF <= bv_unsigned x < shadow_of NF + 8 -> MC x <> None)
      by (intros x Hx; apply GR3, WSH2, Hx).
    (* a frame cell of MT is a cell of MC (part 3 writes the state's mode only) *)
    assert (T3 : forall o x, 0 <= o -> o + 8 <= 568 -> cell s6a_segs MT (FA + o) 8 x -> cell s6a_segs MC (FA + o) 8 x).
    { intros o x H0 H1 Hc. apply (cell_agree_out _ _ _ _ _ _ _ AG3); [| lia | lia | exact Hc].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]]. lia. }
    (** D: the CONST slots, the VAR cells, the C locals *)
    assert (Es1 : is_hold (s_entryM s) = is_hold s /\ is_bits (s_entryM s) = is_bits s
                  /\ HEAD <= is_mode (s_entryM s) <= MEM).
    { destruct (s_entryM_cases s) as [(ET & Es) | (NT & Es)]; rewrite Es.
      - split; [reflexivity|]. split; [reflexivity|]. cbn [is_mode iset_mode]. unfold TYPEDO, HEAD, MEM. lia.
      - split; [reflexivity|]. split; [reflexivity|]. exact Hm. }
    destruct Es1 as (Eh1 & Eb1 & Hm1).
    destruct (cm_cells (s_entryM s) c MC HMC Hni Hno Hai Hao)
      as (F0 & F8 & F24 & F32 & F56 & F64 & F72 & FS0 & FS8 & FS80 & FS88 & FZZ & FZS).
    destruct (ia_en4 MC R3 FA ZP S NF flush FK NO (NI - 4) (is_hold (s_entryM s)) (is_bits (s_entryM s)) RNG
                ltac:(rewrite (Fr3 9%bv eq_refl); exact E9)
                ltac:(rewrite (Fr3 18%bv eq_refl), (Fr2 18%bv eq_refl), (Fr1 18%bv eq_refl); exact G18)
                ltac:(rewrite (Fr3 21%bv eq_refl), (Fr2 21%bv eq_refl), (Fr1 21%bv eq_refl); exact G25)
                ltac:(rewrite (Fr3 27%bv eq_refl), (Fr2 27%bv eq_refl); exact A27)
                ltac:(rewrite (Fr3 1%bv eq_refl), (Fr2 1%bv eq_refl); exact A1)
                ltac:(rewrite (Fr3 16%bv eq_refl); exact B16) ltac:(rewrite (Fr3 14%bv eq_refl); exact B14)
                ltac:(rewrite (Fr3 15%bv eq_refl); exact B15)
                ltac:(lia) ltac:(unfold amem_rng, SHB in Am_Z; lia) ltac:(unfold amem_rng, SHB in Am_S; lia)
                ltac:(lia) Cfl CFK ltac:(lia) ltac:(lia) ltac:(rewrite Eh1; exact Hhold)
                ltac:(rewrite Eb1; exact Hbits) DZF DSF DZS AmF5 Am_Z Am_S FZZ FZS F32 F8 FS80 FS88
                (T3 368 flush ltac:(lia) ltac:(lia) K368)
                ltac:(intros x Hx; apply (cm_map_f _ _ _ _ HMC); lia) Rf5 Rz Rs Rzsh Rsh)
      as (R4 & MD & MS4 & D17 & D23 & D5 & Fr4 & AG4 & GR4 & SL & KEEP).
    assert (HMD : CMEMA v (s_entryM s) c MD).
    { apply (cmA_step v (s_entryM s) c MC MD _ C HMC AG4); [| exact GR4 | exact WSH3 | exact Hput].
      intros x Hx. cbn [in_franges] in Hx. unfold en_F. cbn [in_franges]. destruct Hx as [Hx|[]]. left. lia. }
    assert (WSH4 : forall x : word, shadow_of NF <= bv_unsigned x < shadow_of NF + 8 -> MD x <> None)
      by (intros x Hx; apply GR4, WSH3, Hx).
    (* part 2's frame cells, carried to MD: nine inside part 4's span (kept by ia_en4), two above it *)
    assert (T4 : forall o x, 536 <= o -> o + 8 <= 568 -> cell s6a_segs MC (FA + o) 8 x -> cell s6a_segs MD (FA + o) 8 x).
    { intros o x H0 H1 Hc. apply (cell_agree_out _ _ _ _ _ _ _ AG4); [| lia | lia | exact Hc].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]]. lia. }
    pose proof (KEEP 304 _ ltac:(inl) (T3 304 _ ltac:(lia) ltac:(lia) K304)) as CD304.
    pose proof (KEEP 312 _ ltac:(inl) (T3 312 _ ltac:(lia) ltac:(lia) K312)) as CD312.
    pose proof (KEEP 360 _ ltac:(inl) (T3 360 _ ltac:(lia) ltac:(lia) K360)) as CD360.
    pose proof (KEEP 368 _ ltac:(inl) (T3 368 _ ltac:(lia) ltac:(lia) K368)) as CD368.
    pose proof (KEEP 392 _ ltac:(inl) (T3 392 _ ltac:(lia) ltac:(lia) K392)) as CD392.
    pose proof (KEEP 416 _ ltac:(inl) (T3 416 _ ltac:(lia) ltac:(lia) K416)) as CD416.
    pose proof (KEEP 464 _ ltac:(inl) (T3 464 _ ltac:(lia) ltac:(lia) K464)) as CD464.
    pose proof (KEEP 488 _ ltac:(inl) (T3 488 _ ltac:(lia) ltac:(lia) K488)) as CD488.
    pose proof (KEEP 504 _ ltac:(inl) (T3 504 _ ltac:(lia) ltac:(lia) K504)) as CD504.
    pose proof (T4 536 _ ltac:(lia) ltac:(lia) (T3 536 _ ltac:(lia) ltac:(lia) K536)) as CD536.
    pose proof (T4 560 _ ltac:(lia) ltac:(lia) (T3 560 _ ltac:(lia) ltac:(lia) K560)) as CD560.
    (* the three shadow-valued ones back in shadow_of's form (ia_fslots' and ia_disp's) *)
    rewrite <- shadow_of_div in CD304, CD416, CD504.
    pose proof (ia_nfr8 v C) as N8. unfold IA_NFR in N8.
    assert (ShbD : Arr.u8ro s6a_segs MD (shadow_of NF) ia_hbuf_sh).
    { apply (u8ro_agree _ _ _ _ _ _ AG4); [| apply (u8ro_agree _ _ _ _ _ _ AG3); [| exact Shb]].
      - intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]]. cbn [length ia_hbuf_sh map Z.of_nat Pos.of_succ_nat Pos.succ] in Hy.
        pose proof (no_shadow_inS FA (sp - FA) NF 64 y Am_F Am_N ltac:(lia) ltac:(lia)) as K. rewrite N8 in K. lia.
      - intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]]. cbn [length ia_hbuf_sh map Z.of_nat Pos.of_succ_nat Pos.succ] in Hy.
        pose proof (no_shadow_inS S 7176 NF 64 y Am_S Am_N ltac:(lia) ltac:(lia)) as K. rewrite N8 in K. lia. }
    (** E: the dispatch to the first arm (b2, both image: it stores frame 512 only) *)
    pose proof (cm_sh _ _ _ _ HMD) as (ZSD & _).
    destruct (cm_cells (s_entryM s) c MD HMD Hni Hno Hai Hao)
      as (_ & _ & _ & _ & _ & _ & _ & _ & GS8 & _ & _ & _ & _).
    destruct (ia_disp RNG (is_mode (s_entryM s)) R4 MD FA S Hm1 (cm_rod _ _ _ _ HMD)
                ltac:(rewrite (Fr4 9%bv eq_refl), (Fr3 9%bv eq_refl); exact E9)
                ltac:(rewrite (Fr4 15%bv eq_refl), (Fr3 15%bv eq_refl); exact B15)
                ltac:(lia) Fa2 ltac:(unfold amem_rng, SHB in Am_S; lia) CS3 ltac:(lia)
                CD504 ZSD GS8
                ltac:(apply (SL 440 (-16180)); unfold en_cslots; inl)
                ltac:(apply (SL 528 (S + 56)); unfold en_cslots; inl)
                ltac:(apply (SL 520 (S + 108)); unfold en_cslots; inl)
                ltac:(intros x Hx; apply (cm_map_f _ _ _ _ HMD); lia) Rf2 Rs Rsh Rimg)
      as (R5 & MS5 & X26 & X10 & X29 & Fr5).
    set (M' := wbytes MD (zw (FA + 512)) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3))) in *.
    assert (AG5 : agree_out [(FA + 512, 8)] MD M').
    { subst M'. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; lia |].
      rewrite length_Z_to_le_bytes'. apply sub_franges_here; lia. }
    assert (GR5 : forall x, MD x <> None -> M' x <> None)
      by (intros x Hx; subst M'; apply wbytes_grows; exact Hx).
    assert (HM' : CMEMA v (s_entryM s) c M').
    { apply (cmA_step v (s_entryM s) c MD M' _ C HMD AG5); [| exact GR5 | exact WSH4 | exact Hput].
      intros x Hx. cbn [in_franges] in Hx. unfold en_F. cbn [in_franges]. destruct Hx as [Hx|[]]. left. lia. }
    (* a cell of MD away from frame 512 is a cell of M' *)
    assert (T5 : forall o x, 0 <= o -> (o + 8 <= 512 \/ 520 <= o) -> o + 8 <= 568 ->
                 cell s6a_segs MD (FA + o) 8 x -> cell s6a_segs M' (FA + o) 8 x).
    { intros o x H0 H1 H2 Hc. subst M'.
      apply cell_write_other; [exact Hc | lia | cbn; lia | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
      rewrite length_Z_to_le_bytes'. cbn. lia. }
    (* everything the entry changed, at once *)
    assert (AGA : agree_out [(CSP - 16384, 16384); (FA + 24, 544); (NF, 24); (shadow_of NF, 8); (S + 8, 4)] M M').
    { apply (agree_out_trans _ M MH M'); [apply (agree_out_weaken _ _ _ _ AG1); intros x Hx; cbn [in_franges] in *; unfold IA_CSTK in Hx;
                                          clear - Hx; lia|].
      apply (agree_out_trans _ MH MT M'); [apply (agree_out_weaken _ _ _ _ AG2); intros x Hx; cbn [in_franges] in *;
                                           clear - Hx; lia|].
      apply (agree_out_trans _ MT MC M'); [apply (agree_out_weaken _ _ _ _ AG3); intros x Hx; cbn [in_franges] in *;
                                           clear - Hx; lia|].
      apply (agree_out_trans _ MC MD M'); [apply (agree_out_weaken _ _ _ _ AG4); intros x Hx; cbn [in_franges] in *;
                                           clear - Hx; lia|].
      apply (agree_out_weaken _ _ _ _ AG5). intros x Hx. cbn [in_franges] in *. clear - Hx. lia. }
    exists R5, M'.
    split.
    { eapply mstepsF_trans; [exact MS1|]. eapply mstepsF_trans; [exact MS2|].
      eapply mstepsF_trans; [exact MS3|]. eapply mstepsF_trans; [exact MS4|]. exact MS5. }
    split.
    { unfold W1A. apply (lmemA_of_cmemA v (s_entryM s) c _ M' HM'); cbn [ir_put ir_next ir_out ir_ret ir_left].
      - split.
        + intros r o Hin. pose proof (ia_saved_rng r o Hin) as Ho. unfold IA_SAVE.
          apply (cell_agree_out _ _ _ _ _ _ _ AGA); [| lia | lia | exact (Csv r o Hin)].
          intros y Hy Hin'. cbn [in_franges] in Hin'.
          pose proof (no_shadow_inS FA (sp - FA) NF 64 y Am_F Am_N ltac:(lia) ltac:(cbn in Hy; lia)) as K.
          rewrite N8 in K. unfold lhd in DCF. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. lia.
        + intros o c0 Hin. unfold ia_fslots in Hin. cbn [In] in Hin.
          do 15 (destruct Hin as [Hin|Hin];
                  [injection Hin as <- <-; apply T5; [first [ (clear - Fa2; lia) | lia ] | first [ (clear - Fa2; lia) | lia ] | first [ (clear - Fa2; lia) | lia ] |];
                   first [ solve [apply SL; unfold en_cslots; inl]
                         | exact CD304 | exact CD312 | exact CD360 | exact CD368 | exact CD392 | exact CD416
                         | exact CD488 | exact CD504 | exact CD560 ]
                  |]).
          do 15 (destruct Hin as [Hin|Hin];
                  [injection Hin as <- <-; apply T5; [first [ (clear - Fa2; lia) | lia ] | first [ (clear - Fa2; lia) | lia ] | first [ (clear - Fa2; lia) | lia ] |];
                   first [ solve [apply SL; unfold en_cslots; inl]
                         | exact CD304 | exact CD312 | exact CD360 | exact CD368 | exact CD392 | exact CD416
                         | exact CD488 | exact CD504 | exact CD560 ]
                  |]).
          do 15 (destruct Hin as [Hin|Hin];
                  [injection Hin as <- <-; apply T5; [first [ (clear - Fa2; lia) | lia ] | first [ (clear - Fa2; lia) | lia ] | first [ (clear - Fa2; lia) | lia ] |];
                   first [ solve [apply SL; unfold en_cslots; inl]
                         | exact CD304 | exact CD312 | exact CD360 | exact CD368 | exact CD392 | exact CD416
                         | exact CD488 | exact CD504 | exact CD560 ]
                  |]).
          repeat (destruct Hin as [Hin|Hin];
                  [injection Hin as <- <-; apply T5; [first [ (clear - Fa2; lia) | lia ] | first [ (clear - Fa2; lia) | lia ] | first [ (clear - Fa2; lia) | lia ] |];
                   first [ solve [apply SL; unfold en_cslots; inl]
                         | exact CD304 | exact CD312 | exact CD360 | exact CD368 | exact CD392 | exact CD416
                         | exact CD488 | exact CD504 | exact CD560 ]
                  |]).
          contradiction.
      - rewrite Hno, Z.add_0_r. apply T5; [lia | lia | lia |]. exact CD464.
      - rewrite Hni. apply T5; [lia | lia | lia |]. exact CD536.
      - rewrite Hao. apply T5; [lia | lia | lia |]. apply SL. unfold en_cslots. inl.
      - unfold Z_OK. apply T5; [lia | lia | lia |]. apply SL. unfold en_cslots. inl.
      - rewrite Hao. apply T5; [lia | lia | lia |]. apply SL. unfold en_cslots. inl.
      - apply (u8ro_agree _ _ _ _ _ _ AG5); [| exact ShbD].
        intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]]. cbn [length ia_hbuf_sh map Z.of_nat Pos.of_succ_nat Pos.succ] in Hy.
        pose proof (no_shadow_inS FA (sp - FA) NF 64 y Am_F Am_N ltac:(lia) ltac:(lia)) as K. rewrite N8 in K. lia.
      - reflexivity. }
    split.
    { unfold LREGA_arm, LFIXA, LVARSA, W1A. cbn [w_r ir_next ir_have ir_left ir_hold ir_bits].
      rewrite ?Hni, ?Hai, ?Hao.
      (* each register back to the step that set it *)
      repeat match goal with |- _ /\ _ => split end.
      all: lazymatch goal with
           | |- getr _ ?n = _ =>
               first [ exact X26 | exact X10
                     | rewrite (Fr5 n eq_refl);
                       first [ exact D17 | exact D23 | exact D5
                             | rewrite (Fr4 n eq_refl), (Fr3 n eq_refl);
                               first [ exact E9 | exact B24 | exact B15
                                     | rewrite (Fr2 n eq_refl);
                                       first [ exact A2 | exact A27 | exact A1
                                             | rewrite (Fr1 n eq_refl);
                                               first [exact G8 | exact G18 | exact G25 | exact G3 | exact G4] ] ] ] ]
           end. }
    split.
    { subst M'. rewrite Z.shiftr_div_pow2 by lia. apply cell_write_same; [lia | cbn; lia]. }
    split; [exact X29|].
    split.
    { apply (agree_out_weaken _ _ _ _ AGA). intros x Hx. unfold en_F. cbn [in_franges app] in Hx |- *. unfold IA_NFR, IA_CSTK.
      clear - Hx Fa1 Csp1. lia. }
    intros x Hx. apply GR5, GR4, GR3, GR2, GR1, Hx.
  Qed.
End Entry.
End FXG.
