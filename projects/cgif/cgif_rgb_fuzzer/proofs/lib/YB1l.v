(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the closed start-up certificate stated for either CONFIG_RSEQ flag and checked at both, the flag passed to check and init_acs_of_g, over the hand-off states and band join state computed from the run in YB01r.v with the recorded plan renumbered; trb_startup_closed stated over the run's ProcInput and mmap base in place of its separate fields, with the launch premises valid_launch and entry_launch_ok_va in place of entry_stack_fits and the recorded-kernel premise on the run's kernel, SINV0, argH0 and E0 over the input, and the certificate taken at the run's own flag; valid_input's channel-reader conjunct Hrdr passed to trb_startup for cs_ok's new co_rdr field). *)
(* Modified by Theorem Labs, 2026-12: the certificate startup_cert is checked in the six files YB1lr0.v, YB1lr1.v, YB1l0l.v, YB1l0g.v, YB1l1l.v and YB1l1g.v and joined here by trb_check_from, as in projects/curl/fuzz_bufq/proofs/lib/R/A/AB1m.v; trb_startup_closed keeps its statement. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.cgif.cgif_rgb_fuzzer.images Require Import AsanUbsan.
From OSSVerify.Proofs.cgif.cgif_rgb_fuzzer.lib Require Import
YK11 YK15 YK18 YK00 YK05 YK06 YK0d YK0f YK0g YK0a YK0b.
From OSSVerify.Proofs.cgif.cgif_rgb_fuzzer.lib Require Import
YA01 YA0c YA0e YA0d YA0f YA02 YA00 YA0h.
From OSSVerify.Proofs.cgif.cgif_rgb_fuzzer.lib Require Import
YB11 YB1g YB1j YB1i YB1o YB1k YB05 YB01r.
Unset Lia Cache. Unset Nia Cache.
Local Set Warnings "-abstract-large-number".
Import ListNotations.
Import AX2. Import AX2S. Import APG. Import APSG. Import APSXG.
Open Scope Z_scope.
From OSSVerify.Proofs.cgif.cgif_rgb_fuzzer.lib Require Export YB1ld.
From OSSVerify.Proofs.cgif.cgif_rgb_fuzzer.lib Require YB1lr0 YB1lr1 YB1l0l YB1l0g YB1l1l YB1l1g.
Lemma startup_cert_root : forall rs : bool,
check TSEGS IT0 TRB NX0G YA02.LIMIT (APC.rseq_z rs) (XNG TSEGS trb_XN1) XE0 XB0 (HS_root (APC.rseq_z rs)) Nat.eqb KC0 BFUEL FUEL None
(init_acs_of_g (APC.rseq_z rs) TRB) (root_plan (APC.rseq_z rs)) = COk root_shape.
Proof. intros [|]; [exact YB1lr1.startup_cert_root | exact YB1lr0.startup_cert_root]. Qed.
Lemma startup_cert_le : forall rs : bool,
check TSEGS IT0 TRB NX0G YA02.LIMIT (APC.rseq_z rs) (XNG TSEGS trb_XN1) XE0 XB0 (HS_trb_r (APC.rseq_z rs)) hole_le_trb KC0 BFUEL FUEL None
(band_le (JS_trb_r (APC.rseq_z rs))) YB01rd.cont = COk startup_shape_le.
Proof. intros [|]; [exact YB1l1l.startup_cert_part | exact YB1l0l.startup_cert_part]. Qed.
Lemma startup_cert_gt : forall rs : bool,
check TSEGS IT0 TRB NX0G YA02.LIMIT (APC.rseq_z rs) (XNG TSEGS trb_XN1) XE0 XB0 (HS_trb_r (APC.rseq_z rs)) hole_le_trb KC0 BFUEL FUEL None
(band_gt (JS_trb_r (APC.rseq_z rs))) YB01rd.cont = COk startup_shape_gt.
Proof. intros [|]; [exact YB1l1g.startup_cert_part | exact YB1l0g.startup_cert_part]. Qed.
Lemma startup_live_root : forall rs : bool, lv (root_plan (APC.rseq_z rs)) = true.
Proof. intros [|]; vm_compute; reflexivity. Qed.
Lemma startup_live_cont : lv YB01rd.cont = true.
Proof. vm_compute; reflexivity. Qed.
#[local] Instance trbcert_fx : YK11.FPState := YK11.fx0.
Section a.
Variable sp : word. Variable rdraw : EntryDraw. Variable brk0 mbase : word.
(* 08b1429: over the run's input [inp], as YA02. *)
Variable inp : ProcInput.
#[local] Notation FSQ := (in_fs inp).
Hypothesis Hsp : valid_sp sp. Hypothesis Hbrk : valid_brk TSEGS brk0. Hypothesis Hmb : valid_mmap_base mbase.
Hypothesis Hva : valid_argv (in_argv inp). Hypothesis Hve : valid_envp (in_envp inp).
Hypothesis Huid : valid_id (in_uid inp). Hypothesis Hhw : valid_hwcap (in_hwcap inp).
Hypothesis Hlaunch : valid_launch inp.
Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase rdraw) inp.
(* #38 (rules 12f, 12r): [valid_input]'s own recorded-kernel conjunct
   (75d69e00:Run.v:4596) in place of the whole-record pin; kb_rseq stays free. *)
Hypothesis Hrec : in_kernel inp = recorded_kernel (in_kernel inp).
(* LPS 727298f3: [valid_input]'s channel-reader conjunct, for [cs_ok]'s new last field
   [co_rdr]; [YB1k.trb_startup] takes it right after [Hrec]. *)
Hypothesis Hrdr : in_channel_reader inp = true.
Variable HOLES : nat -> env -> Fs.Fs -> TSet.
Hypothesis HOLES_agree : forall h E E' fs', env_agree NX0G E E' -> HOLES h E fs' = HOLES h E' fs'.
Hypothesis HOLES_nil : forall h E fs', HOLES h E fs' [].
Hypothesis HOLES_le : forall h' h E fs' tr, hole_le_trb h' h = true -> HOLES h' E fs' tr -> HOLES h E fs' tr.
Hypothesis HOLES_sound :
holes_stmt TSEGS TRB YA02.LIMIT (YA02.TOP sp) (HS_trb_r (APC.rseq_z (kb_rseq (in_kernel inp))))
(SINV0 TRB TPH sp rdraw brk0 mbase inp) (argH0 sp rdraw inp) HOLES FSQ.
Theorem trb_startup_closed :
srealizes TSEGS (init_config TSEGS AsanUbsan.M.init_pc TPH sp brk0 mbase rdraw YA02.LIMIT
inp)
(sd HOLES t_nil (E0 sp rdraw brk0 inp) FSQ startup_shape).
Proof.
pose (HOLES_root := fun (h : nat) (E : env) (fs' : Fs.Fs) =>
sd HOLES t_nil E fs' (if Nat.eqb h 50 then startup_shape_le else startup_shape_gt)).
assert (Hagree : forall h E E' fs', env_agree NX0G E E' -> HOLES_root h E fs' = HOLES_root h E' fs').
{ intros h E1 E2 fs' Hag. unfold HOLES_root.
assert (Hv : shape_vars_lt NX0G (if Nat.eqb h 50 then startup_shape_le else startup_shape_gt) = true)
by (destruct (Nat.eqb h 50); vm_compute; reflexivity).
eapply sd_agree; first [exact Hv | eassumption]. }
assert (Hnil : forall h E fs', HOLES_root h E fs' []).
{ intros h E1 fs'. unfold HOLES_root. eapply sd_has_nil; first [exact HOLES_nil | exact eq_refl]. }
assert (Hholes : holes_stmt TSEGS TRB YA02.LIMIT (YA02.TOP sp)
(HS_root (APC.rseq_z (kb_rseq (in_kernel inp))))
(SINV0 TRB TPH sp rdraw brk0 mbase inp) (argH0 sp rdraw inp) HOLES_root FSQ).
{ intros h ch Hh E1 R1 FULL1 model1 HC1. unfold HOLES_root. unfold HS_root in Hh.
destruct (Nat.eqb h 50) eqn:H50; [injection Hh as <- | destruct (Nat.eqb h 51); [injection Hh as <- | discriminate Hh]].
- eapply trb_check_from with (cs := band_le (JS_trb_r (APC.rseq_z (kb_rseq (in_kernel inp)))))
(p := YB01rd.cont) (s := startup_shape_le);
first [exact IT0_ok | exact (startup_cert_le (kb_rseq (in_kernel inp))) | exact startup_live_cont | exact HC1 | eassumption].
- eapply trb_check_from with (cs := band_gt (JS_trb_r (APC.rseq_z (kb_rseq (in_kernel inp)))))
(p := YB01rd.cont) (s := startup_shape_gt);
first [exact IT0_ok | exact (startup_cert_gt (kb_rseq (in_kernel inp))) | exact startup_live_cont | exact HC1 | eassumption].
}
assert (Hsub : forall h' h E fs' tr, Nat.eqb h' h = true -> HOLES_root h' E fs' tr -> HOLES_root h E fs' tr).
{ intros h' h E1 fs' tr Hh H. apply Nat.eqb_eq in Hh. subst h'. exact H. }
pose proof (trb_startup sp rdraw brk0 mbase inp Hsp Hbrk Hmb Hva Hve Huid Hhw Hlaunch Hlau Hrec Hrdr
IT0 IT0_ok (HS_root (APC.rseq_z (kb_rseq (in_kernel inp)))) Nat.eqb
(root_plan (APC.rseq_z (kb_rseq (in_kernel inp)))) root_shape KC0 BFUEL FUEL
(startup_cert_root (kb_rseq (in_kernel inp))) (startup_live_root (kb_rseq (in_kernel inp)))
HOLES_root Hagree Hnil Hsub Hholes) as Hs.
exact Hs.
Qed.
End a.
