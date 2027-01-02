(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: module paths changed for libreac/fuzz_knock; the start-up statement is the donor's and startup_shape is unchanged - the donor checker returns exactly this shape on fuzz_knock's own states (COk, measured). *)
(* Modified by Theorem Labs, 2026-10: taken for reac-pw/fuzz_qdisc image A from proofs/libreac/fuzz_knock/lib/A/AB1m.v (= cgif's startup_shape); ab1m.py checked startup_shape against the donor checker's run on fuzz_qdisc.asan's own states (Cert: (0, 0, Some startup_shape)); module paths changed (a Theorem Labs lane). *)
(* Modified by Theorem Labs, 2026-11: made from A/AB1m.v for the ASan run at the 16 GiB limit (lib/BudgetWit/AW), with the modules it imports from that set renamed to their twins (suffix _w). *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the launch's ProcInput and its entry-launch facts; the CONFIG_RSEQ-symbolic auxiliary vector; the launch variables of the start-up plan (V_G, V_HW and the CONFIG_RSEQ flag); the stack strings at the top of the stack VMA (with the exec file name); the launch's free SIGPIPE disposition; the start-up hand-off states made in the build per CONFIG_RSEQ flag); internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: [startup_cert] follows from A/AB1m.v's [run_cert] by
   common/BudgetWit/AW/PlanTw_w.v, without a run of its own. *)
(* Modified by Theorem Labs, 2026-12: 2 comments reworded. *)
(* Read from: fuzz_qdisc.asan (reac-pw/fuzz_qdisc asan) sha256 980e2b8458528060633e6c98fff20d2f46b97738c06eae4307d09f59c82c890e; unstripped twin sha256 d77ead7cec5c42ebc28aff0443565f333cbb4dd08f5f1101d3deb805d5e34aac *)
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.reac_pw.fuzz_qdisc.images Require Import Asan.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YK11 YK15.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.BudgetWit.AW Require Import YK18_w.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YK00 YK04.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.BudgetWit.AW Require Import YK05_w.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YK0c YK0e YK0f YK09 YK0a.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YA01.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.BudgetWit.AW Require Import YA0c_w YA0e_w YA0d_w YA0f_w YA02_w YA00_w YA0h_w.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.A Require Import AB12.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.BudgetWit.AW Require Import AB1h_w AB1k_w.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.BudgetWit.AW Require Import YB1j_w.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.BudgetWit.AW Require Import AB1p_w AB1l_w AB05_w.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.BudgetWit.AW Require Import AB01r_w.
From OSSVerify.Common.BudgetWit.AW Require PlanTw_w.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.A Require AB1m.
Unset Lia Cache. Unset Nia Cache.
Local Set Warnings "-abstract-large-number".
Import ListNotations.
Import AX2. Import AX2S. Import APG. Import APSG. Import APSXG.
Open Scope Z_scope.
Definition BFUEL : nat := 400000%nat.
Definition KC0 : nat := 0%nat.
Definition FUEL : nat := 3000%nat.
Definition IT0 : itab := AB1m.IT0.
Lemma IT0_ok : itab_sound TSEGS IT0.
Proof. apply mk_itab_ranges_sound. Qed.
Definition hole_le_tfib (h1 h2 : nat) : bool := true.
Definition startup_shape : shape :=
(SCase (EVar 6) 10 (SAlt2 (SAlt2 (SHole 8) (SHole 9)) (SAlt2 (SHole 0) (SHole 1))) (SCase (EVar 6) 1802 (SAlt2 (SAlt2 (SHole 24) (SHole 25)) (SAlt2 (SHole 16) (SHole 17))) (SAlt2 (SHole 36) (SHole 32)))).
(* THE CERTIFICATE OVER A FREE CONFIG_RSEQ FLAG.  The flag is [kb_rseq] of the run's own
   kernel record, which [Run.valid_input] leaves free.  The run stands in A/AB1m.v ([run_cert]), at
   this library's limit and for both flags.  Here nothing is run: the two computations, one per
   flag, only show that this library's plan is A/'s plan written in this library's plan type
   ([PlanTw_w.T]), and [PlanTw_w.check_twin] then turns [run_cert] into this certificate. *)
Lemma startup_cert : forall rs : bool,
check TSEGS IT0 TFIB NX0G YA02_w.LIMIT (rseq_z rs) (XNG TSEGS tfib_XN1) XE0 XB0 (HS_tfib_r (rseq_z rs)) hole_le_tfib KC0 BFUEL FUEL None
(init_acs_of_g (rseq_z rs) TFIB) (startup_plan_tfib_r (rseq_z rs))
= COk startup_shape.
Proof.
intros rs. assert (E : startup_plan_tfib_r (rseq_z rs) = PlanTw_w.T (AB01r.startup_plan_tfib_r (rseq_z rs))) by
(destruct rs; vm_compute; reflexivity).
rewrite E. exact (PlanTw_w.check_twin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (AB1m.run_cert rs)).
Qed.
#[local] Instance tfibcert_fx : YK11.FPState := YK11.fx0.
Section a.
Variable sp : word. Variable rdraw : EntryDraw. Variable brk0 mbase : word. Variable argv envp : list (list byte).
Variable fs : Fs.Fs. Variable stdin : InputStream. Variables uid gid hw : word. Variable groups : list word. Variable net : NetQueue.
Variables nofile sigmask : word.
Variable urnd : InputStream. Variable tmp : Fs.Fs.
Variable kb : KernelBuild. Variable execfn : list byte. Variable sdef : bool.
Let INP : ProcInput := YA02_w.inp argv envp fs stdin uid gid hw groups net nofile sigmask urnd tmp kb execfn sdef.
Let RZ : Z := rseq_z (kb_rseq (in_kernel INP)).
#[local] Notation FSQ := (fs_seed_tmp fs tmp).
Hypothesis Hsp : valid_sp sp. Hypothesis Hbrk : valid_brk TSEGS brk0. Hypothesis Hva : valid_argv argv. Hypothesis Hve : valid_envp envp.
Hypothesis Hfit : entry_stack_fits sp argv envp. Hypothesis Huid : valid_id uid. Hypothesis Hhw : valid_hwcap hw.
Hypothesis Hmb : valid_mmap_base mbase. Hypothesis Hnof : valid_nofile nofile. Hypothesis Hsig : valid_sigmask INP.
Hypothesis Hvl : valid_launch INP. Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase rdraw) INP.
Variable HOLES : nat -> env -> Fs.Fs -> TSet.
Hypothesis HOLES_agree : forall h E E' fs', env_agree NX0G E E' -> HOLES h E fs' = HOLES h E' fs'.
Hypothesis HOLES_nil : forall h E fs', HOLES h E fs' [].
Hypothesis HOLES_le : forall h' h E fs' tr, hole_le_tfib h' h = true -> HOLES h' E fs' tr -> HOLES h E fs' tr.
Hypothesis HOLES_sound :
holes_stmt TSEGS TFIB YA02_w.LIMIT (YA02_w.TOP sp) (HS_tfib_r RZ)
(SINV0 TPH sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nofile sigmask urnd tmp kb execfn sdef Asan.M.init_pc)
(argH0 sp rdraw argv envp fs stdin uid gid hw groups net nofile sigmask urnd tmp kb execfn sdef) HOLES FSQ.
Theorem tfib_startup_closed :
srealizes TSEGS (init_config TSEGS Asan.M.init_pc TPH sp brk0 mbase rdraw YA02_w.LIMIT INP)
(sd HOLES t_nil (E0 sp rdraw brk0 argv envp fs stdin uid gid hw groups net nofile sigmask urnd tmp kb execfn sdef) FSQ startup_shape).
Proof.
(* [startup_cert] at the run's own flag: the caller supplies the branch. *)
eapply tfib_startup;
solve [ assumption | exact IT0_ok | exact (startup_cert (kb_rseq (in_kernel INP))) ].
Qed.
End a.
