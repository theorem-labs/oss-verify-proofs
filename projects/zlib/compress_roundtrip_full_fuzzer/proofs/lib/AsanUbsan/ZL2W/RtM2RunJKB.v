(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2RunJKB — stream_done's contract at K, the budget-indexed J (              ,           ;           s2,
      the 30 min K pilot of the JM half).  NEW.  Over g-residue's K statement layer (w5ab/j4: RtM2MemDefsJKB 8edfdaa6,
      RtM2MemDefsJB         , GzCallJB r3         ) and my J pilot ZL2W.RtM2RunJB.

    [callJ_lowerK]: a one-link J contract at [gl] is a two-link one at ([gl], [gl']) for any weaker post link [gl'].
    So a piece that makes NO credit-charging call gets its K contract from its J proof at [gl := glk kcr rrm] and the
    link's monotonicity in the credit floor ([glk k' R] is weaker than [glk k R] when k' <= k; at AX that is
    RtEnvBXLawsJK.glk_mono), whatever its cost (cost >= 0).  stream_done is such a piece. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs Core.ZL2W.RtM2Run AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2KitB
  AsanUbsan.ZL2W.RtM2MemDefsB AsanUbsan.ZL2W.RtM2CoreB AsanUbsan.ZL2W.RtM2KitB2 AsanUbsan.ZL2W.RtM2RunB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.GzCallJB
  AsanUbsan.ZL2W.RtM2MemDefsJB AsanUbsan.ZL2W.RtM2MemDefsJKB AsanUbsan.ZL2W.RtM2KitB2J AsanUbsan.ZL2W.RtM2RunJB.
(** K r2 (g-residue           , sole editor of the 8 walks by               's        offer): env_lawsJ2; the K
    r2 pre adds the run's home, which the J proof does not read (callJ_lowerK_pre). *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtEnvLawsJB
  AsanUbsan.ZL2W.RtEnvLawsJ2B.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).

(** a one-link J contract is a two-link one at any weaker post link *)
Lemma callJ_lowerK : forall step nexit silent MR (RT : RT_iface.rt_sig) {St ptr Cl : Type}
    (env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop)
    (frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop)
    (gl gl' : RT_iface.rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop) {A : Type}
    pc stk O (act : @M St A) X K (O' : A -> list (ptr * Z)) pre R,
  (forall Σ c s m O0 sp tp lo, gl Σ c s m O0 sp tp lo -> gl' Σ c s m O0 sp tp lo) ->
  call_contractJ step nexit silent MR RT env frame gl pc stk O act X K O' pre R ->
  call_contractJ2 step nexit silent MR RT env frame gl gl' pc stk O act X K O' pre R.
Proof.
  intros step nexit silent MR RT St ptr Cl env frame gl gl' A pc stk O act X K O' pre R HM HC.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
    HE HG HP H1 H2 H3.
  eapply JM_mono;
    [exact (HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
              Σ HE HG HP H1 H2 H3)|].
  intros a s' Σ' ms' [Hp Hg]. split; [exact Hp| exact (HM _ _ _ _ _ _ _ _ Hg)].
Qed.

(** K r2 (g-residue): the same at a stronger pre (the K r2 pre adds the run's home, which the J proof does not
    read) *)
Lemma callJ_lowerK_pre : forall step nexit silent MR (RT : RT_iface.rt_sig) {St ptr Cl : Type}
    (env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop)
    (frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop)
    (gl gl' : RT_iface.rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop) {A : Type}
    pc stk O (act : @M St A) X K (O' : A -> list (ptr * Z)) pre pre' R,
  (forall Σ c s m O0 sp tp lo, gl Σ c s m O0 sp tp lo -> gl' Σ c s m O0 sp tp lo) ->
  call_contractJ step nexit silent MR RT env frame gl pc stk O act X K O' pre R ->
  (forall c s m sp a0 a1 a2 a3 a4 a5 a6 a7, pre' c s m sp a0 a1 a2 a3 a4 a5 a6 a7 -> pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7) ->
  call_contractJ2 step nexit silent MR RT env frame gl gl' pc stk O act X K O' pre' R.
Proof.
  intros step nexit silent MR RT St ptr Cl env frame gl gl' A pc stk O act X K O' pre pre' R HM HC HP'.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
    HE HG HP H1 H2 H3.
  eapply JM_mono;
    [exact (HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
              Σ HE HG (HP' _ _ _ _ _ _ _ _ _ _ _ _ HP) H1 H2 H3)|].
  intros a s' Σ' ms' [Hp Hg]. split; [exact Hp| exact (HM _ _ _ _ _ _ _ _ Hg)].
Qed.

Section RunJK.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : RT_iface.rt_sig.
Context {St ptr Cl : Type}.
Hypothesis JMEVT : JM_evt_stmt step nexit silent MR RT (St := St).
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable hstk : rt_hcallee -> Z.
Variable dsr : zDS z -> mem -> Z -> Prop.
Variable isr : zIS z -> mem -> Z -> Prop.
Variable dsown : zDS z -> list (ptr * Z).
Variable isown : zIS z -> list (ptr * Z).
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis MON : rt_eff_spec_monad e.
Hypothesis DSR_K : forall ds m m' S, dsr ds m S -> keeps psegs ((S + 48, S + 112) :: fp_of addr (dsown ds)) m m' ->
  dsr ds m' S.
Hypothesis ISR_K : forall is m m' S, isr is m S -> keeps psegs ((S + 48, S + 112) :: fp_of addr (isown is)) m m' ->
  isr is m' S.
Hypothesis LSE : law_sha_env env.
Hypothesis LSP : law_sha_place env client.
Hypothesis HSD : 16 <= hstk HStreamDone.
Hypothesis CLAWS : client_laws env frame client.
(** the budget-indexed link family and its two facts: the J laws at every index (at AX: the RtEnvBXLawsJK.AXJK lemmas), and
    monotonicity in the credit floor (at AX: RtEnvBXLawsJK.glk_mono) *)
Variable glk : Z -> Z -> RT_iface.rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable ffr : Cl -> St -> Z -> Prop.
(** K r2: the stream home's held predicate (the spec's last argument) *)
Variable ffheld : Cl -> St -> mem -> Z -> Prop.
Hypothesis LAWSJK : forall k R, RtEnvLawsJ2B.env_lawsJ2 RT addr env client ffr (glk k R).
Hypothesis GLK_MONO : forall k k' R Σ c s m O sp tp lo, k' <= k ->
  glk k R Σ c s m O sp tp lo -> glk k' R Σ c s m O sp tp lo.
(** the instance's cost for stream_done: any non-negative one *)
Variable cost_sd : list (ptr * Z) -> mrun z -> Z -> Z -> Z -> Z.
Hypothesis COST_NN : forall Ob r R PL total, 0 <= cost_sd Ob r R PL total.

Local Notation rcore := (rcore_cA z addr dsr isr).
Local Notation rown := (rown_c z dsown isown).

Theorem rta_stream_done_cJK :
  rta_stream_done_specJK step nexit silent MR RT e z addr env frame client hstk rcore rown glk cost_sd ffr ffheld.
Proof.
  intros kcr rrm Ob r R PL total Hc.
  eapply (callJ_lowerK_pre step nexit silent MR RT env frame (glk kcr rrm) (glk (kcr - cost_sd Ob r R PL total) rrm)).
  - intros Σ c s m O0 sp tp lo H. apply (GLK_MONO kcr); [pose proof (COST_NN Ob r R PL total); lia| exact H].
  - exact (rta_stream_done_cJ step nexit silent MR RT JMEVT e z addr env frame client hstk dsr isr dsown isown LAWS MON
             DSR_K ISR_K LSE LSP HSD CLAWS (glk kcr rrm) ffr (LAWSJK kcr rrm) Ob r R PL total).
  - (* K r2: stream_done does not read the run's home *)
    intros c s m sp a0 a1 a2 a3 a4 a5 a6 a7 H. cbv beta in H |- *. tauto.
Qed.
End RunJK.
