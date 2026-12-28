(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YN3e.v, with its module paths and addresses changed. *)
(* Modified by Theorem Labs, 2026-10: ported from libreac/fuzz_decode proofs/libreac/fuzz_decode/lib/U/Reusable/YN3e.v for libdiginet/fuzz_transport; 16 image values moved to fuzz_transport's binaries by symbol and offset (provenance/evidence/kit-relocation/values.tsv); module path OSSVerify.Proofs.libdiginet.fuzz_transport.lib. *)
(* Modified by Theorem Labs, 2026-11: made from U/Reusable/YN3e.v: its realizes lemmas (src0_start_gen, src0_start) and its tactics restated over BudgetWit.Rzb.rzb, for the UBSan build (image U). *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the launch's ProcInput (the inp, mbase and brk variables and the valid_launch and entry_launch_ok_va facts)); launch_auxv / vdso_text_base at the entry's stack pointer (LPS b84e73ef); internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: module names: Reusable.YN3u and 4 other modules in place of removed files with the same code; Reusable.YK0h and 10 other modules in place of removed files that only loaded them. *)
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require Import YK11 YK0h YK0i YK14 YK1a YK1b YK15 YK0n.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.U.Reusable Require Import YP0n.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require Import YP0m YP09 YP02 YP0l YP0k.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.U.Reusable Require Import YP06 YP03.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require Import YP08.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.U.Reusable Require Import YP04 YL02.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require Import YN3u.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.U.Reusable Require Import YH00 YH01 YN3h.
From OSSVerify.libdiginet.fuzz_transport.images Require Import Ubsan.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.U.Reusable Require Import YN3e.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.BudgetWit Require Import Rzb.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.BudgetWit.U Require Import RunB.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
#[local] Existing Instance YK11.fx0.
Open Scope bv_scope.
Open Scope Z_scope.

(** * The start of the process over [rzb]

    [YN3e.src0_start_gen] and [YN3e.src0_start] take the process from
    [init_config] through musl's [_start_c] and [__libc_start_main] to the call of
    [main], as a [YK15.realizes] proof.  This file restates both over
    [BudgetWit.Rzb.rzb] ([realizes] with no cut and a grant check at each node):

    - [src0_start_gen_b] mirrors [YN3e.src0_start_gen];
    - [src0_start_b] mirrors [YN3e.src0_start].

    The statements are YN3e's with [realizes] written [rzb]; the binders are the
    same and in the same order (section [f] has YN3e's section variables).  The
    proofs are YN3e's with these renames: [rz_msteps] is [Rzb.rzb_msteps],
    [rz_set_tid_first] is [RunB.rzb_set_tid_first], and the goal patterns match
    [rzb] for [realizes].  The runs are taken by [RunB]'s copies of [sym_run_with]
    and [sym_run_to_with].  Those lemmas build each [rzb] node with its
    [grant_ok]; no node is built in this file, so no statement has a new
    hypothesis.

    Tactics of YN3e copied here under their own names: [sym_spliceL] (its body
    names [rz_msteps], here [rzb_msteps]), and [reg_of] and [sym_add_chunk_sem]
    (bodies unchanged; YN3e defines them inside its section [f]).

    YN3e's section [f] lemmas that the proof of [src0_start_gen] uses
    ([alias_memset_ok], [alias_envp_ok], [ews1], [ews2], [ews4], [ews5], [ews7],
    [ews8], [envp_block_reads], [argv0_reads]) are YN3e's own: each is bound here
    by a [Let] to YN3e's closed lemma at this section's variables, so the proof
    text names them as YN3e's does. *)

Section f.
Local Set Default Proof Using "All".
Variable inp : ProcInput.
Variable mbase sp brk : word.
Variable rnd : EntryDraw.
Hypothesis Hsp : valid_sp sp.
Hypothesis Hva : valid_argv (in_argv inp).
Hypothesis Hve : valid_envp (in_envp inp).
Hypothesis Hvl : valid_launch inp.
Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp brk mbase rnd) inp.
Local Notation argv := (in_argv inp) (only parsing).
Local Notation envp := (in_envp inp) (only parsing).
Let alias_memset_ok := YN3e.alias_memset_ok inp mbase sp brk rnd Hsp Hva Hve Hvl Hlau.
Let alias_envp_ok := YN3e.alias_envp_ok inp mbase sp brk rnd Hsp Hva Hve Hvl Hlau.
Let ewm1 := YN3e.ewm1 inp mbase sp brk rnd Hsp Hva Hve Hvl Hlau.
Let ewm2 := YN3e.ewm2 inp mbase sp brk rnd Hsp Hva Hve Hvl Hlau.
Let ewm4 := YN3e.ewm4 inp mbase sp brk rnd Hsp Hva Hve Hvl Hlau.
Let ewm5 := YN3e.ewm5 inp mbase sp brk rnd Hsp Hva Hve Hvl Hlau.
Let ewm7 := YN3e.ewm7 inp mbase sp brk rnd Hsp Hva Hve Hvl Hlau.
Let ewm8 := YN3e.ewm8 inp mbase sp brk rnd Hsp Hva Hve Hvl Hlau.
Let ewm9 := YN3e.ewm9 inp mbase sp brk rnd Hsp Hva Hve Hvl Hlau.
Let edm7 := YN3e.edm7 inp mbase sp brk rnd Hsp Hva Hve Hvl Hlau.
Let ews1 := YN3e.ews1 inp mbase sp brk rnd Hsp Hva Hve Hvl Hlau.
Let ews2 := YN3e.ews2 inp mbase sp brk rnd Hsp Hva Hve Hvl Hlau.
Let ews4 := YN3e.ews4 inp mbase sp brk rnd Hsp Hva Hve Hvl Hlau.
Let ews5 := YN3e.ews5 inp mbase sp brk rnd Hsp Hva Hve Hvl Hlau.
Let ews7 := YN3e.ews7 inp mbase sp brk rnd Hsp Hva Hve Hvl Hlau.
Let ews8 := YN3e.ews8 inp mbase sp brk rnd Hsp Hva Hve Hvl Hlau.
Let envp_block_reads := YN3e.envp_block_reads inp mbase sp brk rnd Hsp Hva Hve Hvl Hlau.
Let argv0_reads := YN3e.argv0_reads inp mbase sp brk rnd Hsp Hva Hve Hvl Hlau.
Ltac sym_spliceL HS Hms k E' Hagree upd :=
lazymatch type of HS with st_ok ?segs ?E ?ss ?ms =>
lazymatch type of Hms with msteps _ _ (mkst ?regs' (Z_to_bv 64 ?pc') _ _) =>
let Hshape := fresh "Hshape" in
pose proof (st_ok_mkst segs E ss ms HS eq_refl) as Hshape;
rewrite Hshape; eapply rzb_msteps; [assumption | assumption | exact Hms | ];
rewrite Hshape in HS; clear Hshape;
unshelve epose proof (st_ok_set_regs segs k E E' ss _ regs' _ pc' _ upd HS Hagree _ _ _ _ _);
[ vm_compute; reflexivity
| reflexivity
| vm_compute; reflexivity
|
|
| clear HS Hms;
match goal with Hn : st_ok _ _ (set_regs_pc _ _ _) _ |- _ => rename Hn into HS end;
sym_norm HS ]
end end.
Ltac reg_of HS r H :=
pose proof (st_ok_reg src0segs _ _ _ r HS) as H;
eval_sr_get_in H; cbn [sv_denot] in H; rewrite ?Z.add_0_r, ?Z_to_bv_bv_unsigned in H.
Ltac sym_add_chunk_sem HS b c :=
lazymatch type of HS with
| st_ok ?segs ?E ?ss ?ms =>
let r := eval vm_compute in (add_chunk_sem (ss_mem ss) b c) in
lazymatch r with
| Some (?rs', ?cs) =>
let H := fresh "Hadd" in let HS' := fresh "HS'" in
assert (H : add_chunk_sem (ss_mem ss) b c = Some (rs', cs)) by (vm_compute; reflexivity);
unshelve epose proof (st_ok_add_chunk_sem segs E ss ms b c rs' cs HS H _) as HS';
[ cbn [base_val ms_mem]
| clear H HS; rename HS' into HS;
lazymatch type of HS with st_ok _ _ ?ss2 _ =>
let ss3 := eval vm_compute in ss2 in change (st_ok segs E ss3 ms) in HS end ]
| None => fail "sym_add_chunk_sem: chunk not inside a region of that base"
end
end.
Lemma src0_start_gen_b : forall (two : bool) model T,
(if two then (2 <= length argv)%nat else True) ->
m_halted model = None -> m_vm_lazy model = [] -> m_tid model = None ->
(forall ms tid, 0 < bv_unsigned tid < 4194304 ->
st_ok src0segs (E_main sp inp tid rnd) (ss_main two) ms ->
runs_at (bv_unsigned sp) (ms_mem ms) (runs_main two sp inp rnd) ->
rzb src0segs (mkCfg ms (with_tid tid model)) T) ->
rzb src0segs (mkCfg (init_machine_state src0segs Ubsan_init_pc Ubsan_phdrs sp mbase rnd inp) model) T.
Proof.
intros two model T Htwo Hh Hlz Htid K.
pose proof (layout_facts src0segs Ubsan_phdrs inp mbase Ubsan_init_pc sp brk rnd Hsp Hva Hve Hvl Hlau) as L. pose proof (auxv_bytes_range (kb_rseq (in_kernel inp))) as AR.
unfold SP_LO, SP_HI in L.
pose proof (proj1 Hva) as HA. pose proof (proj1 Hve) as HE.
pose proof (src0_init_st_ok inp mbase sp brk rnd (xw_main inp rnd (Z_to_bv 64 0)) (xd_st inp sp mbase rnd) two
Hsp Hva Hve Hvl Hlau eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Htwo) as HS.
change (st_ok src0segs (E_st sp inp mbase rnd (Z_to_bv 64 0)) (src0_ss0 (kb_rseq (in_kernel inp)) two)
(init_machine_state src0segs Ubsan_init_pc Ubsan_phdrs sp mbase rnd inp)) in HS.
apply (st_ok_add_alias src0segs _ _ _ (fst alias_memset) (snd alias_memset)) in HS; [|apply alias_memset_ok].
apply (st_ok_add_alias src0segs _ _ _ (fst alias_envp) (snd alias_envp)) in HS; [|apply alias_envp_ok].
change (st_ok src0segs (E_st sp inp mbase rnd (Z_to_bv 64 0)) (ss_start (kb_rseq (in_kernel inp)) two)
(init_machine_state src0segs Ubsan_init_pc Ubsan_phdrs sp mbase rnd inp)) in HS.
pose proof (runs_main_init inp mbase sp brk rnd Hsp Hva Hve Hvl Hlau two Htwo) as HR.
(* The four start-up runs: the kernel's rseq flag only selects the auxv's length in the symbolic state;
   the environment E keeps it symbolic. *)
destruct (Sumbool.sumbool_of_bool (kb_rseq (in_kernel inp))) as [Ers|Ers];
rewrite (ss_start_rs _ _ two Ers) in HS; destruct two.
all: sym_run_with src0tbl_ok HS.
all: idtac "PHASE B".
all: reg_of HS (9%bv:reg) H9.
all: lazymatch goal with |- rzb _ (mkCfg ?ms _) _ =>
destruct (envp_block_reads (ms_mem ms) (Z_to_bv 64 0) (runs_at_nth _ (ms_mem ms) _ 0 _ _ HR eq_refl))
as (Hnz & Hz & Hnw);
destruct (src0_envp_count (length envp) (ms_regs ms) (ms_mem ms) (seg_rom src0segs) _ H9 Hnz Hz Hnw)
as (regs1 & Hms & R10 & R9 & Rfr) end.
all: lazymatch type of HS with st_ok _ ?E _ _ =>
sym_spliceL HS Hms 9%nat E (env_agree_refl 9%nat E) upd_envp end;
[ sym_splice_frame Rfr
| repeat constructor; cbn [fst snd sv_denot];
[ exact R10 | rewrite R9, Z.add_0_r, ews4, ews5; apply (f_equal (Z_to_bv 64)); lia ]
| ].
all: clear H9 Hnz Hz Hnw R10 R9 Rfr.
all: idtac "PHASE C".
all: sym_run_to_with src0tbl_ok HS 0x18b0c; clear regs1.
all: idtac "PHASE D".
all: reg_of HS (8%bv:reg) H8; reg_of HS (10%bv:reg) H10.
all: pose proof (z_argv_bounds src0segs Ubsan_phdrs inp mbase Ubsan_init_pc sp brk rnd Hsp Hva Hve Hvl Hlau 0 ltac:(lia)) as B0.
all: lazymatch goal with |- rzb _ (mkCfg ?ms _) _ =>
destruct (src0_progname_scan (nth 0 argv []) _ (ms_mem ms) (seg_rom src0segs) (ms_regs ms)
(argv_no_nul src0segs Ubsan_phdrs inp mbase Ubsan_init_pc sp brk rnd Hsp Hva Hve Hvl Hlau 0 ltac:(lia))
ltac:(rewrite ews1; lia)
ltac:(left; rewrite ews1; unfold PROGNAME; lia)
H8 H10
(argv0_reads (ms_mem ms) (Z_to_bv 64 0) (runs_at_nth _ (ms_mem ms) _ 1 _ _ HR eq_refl)))
as (regs2 & Hms & R11 & R12 & R13 & Rfr) end.
all: pose proof (st_ok_mkst src0segs _ _ _ HS eq_refl) as Hshape;
rewrite Hshape; (eapply rzb_msteps; [exact Hh | exact Hlz | exact Hms | ]);
rewrite Hshape in HS; clear Hshape Hms.
all: lazymatch goal with |- rzb _ (mkCfg (mkst _ _ ?m' _) _) _ =>
lazymatch m' with wbytes _ _ ?bs =>
lazymatch type of HS with st_ok _ ?E ?ss (mkst _ _ ?m _) =>
let rs' := eval vm_compute in (opt_mem (store_region (ss_mem ss) None 0x636a0 8 (CVal 8 (SOff 7 0)))) in
assert (HCB : forall i, 0 <= i < Z.of_nat (length bs) ->
cbyte src0segs E (base_val E None + 0x636a0) (CVal 8 (SOff 7 0)) i = nth_error bs (Z.to_nat i));
[ intros i Hi; rewrite length_N_to_le_bytes in Hi;
change (CVal 8 (SOff 7 0)) with (CVal (N.of_nat 8) (SOff 7 0));
rewrite (st_bytes_cbyte src0segs E) by lia;
unfold word_to_le_bytes; rewrite Z_to_le_bytes_st; do 2 f_equal;
cbn [sv_denot]; rewrite Z.add_0_r, ews7, ews1; reflexivity
| ];
pose proof (proj2 (swrite_sound src0segs E m (ss_mem ss) None 0x636a0 (CVal 8 (SOff 7 0)) bs rs'
(st_ok_mem_ok src0segs E ss _ HS)
ltac:(rewrite length_N_to_le_bytes; vm_compute; reflexivity)
ltac:(rewrite length_N_to_le_bytes; lia)
ltac:(rewrite length_N_to_le_bytes; reflexivity) HCB)) as HM;
change (mem_ok src0segs E m' rs') in HM;
unshelve epose proof (st_ok_set_regs_mem src0segs 9%nat E E ss _ regs2 _ 0x18b30 m m' rs' upd_progname
HS (env_agree_refl 9%nat E) _ _ _ _ HM) as HS';
[ vm_compute; reflexivity
| reflexivity
| sym_splice_frame Rfr
| repeat constructor; cbn [fst snd sv_denot];
[ rewrite R11, Z.add_0_r, ews2, ews1; reflexivity | exact R12 | exact R13 ]
| clear HS HM HCB; rename HS' into HS;
apply (runs_at_wbytes_below (bv_unsigned sp) m _ (Z_to_bv 64 PROGNAME) bs) in HR;
[ | rewrite length_N_to_le_bytes; change (bv_unsigned (Z_to_bv 64 PROGNAME)) with PROGNAME;
unfold PROGNAME; lia ] ]
end end end.
all: clear H8 H10 R11 R12 R13 Rfr.
all: sym_add_fact HS 7%nat str_fact;
[ unfold str_fact, SP_LO, SP_HI, K_stack; cbn [af_lo af_hi af_al2]; rewrite ews7;
pose proof (progname_off_le (nth 0 argv []));
pose proof (z_argv_fits src0segs Ubsan_phdrs inp mbase Ubsan_init_pc sp brk rnd Hsp Hva Hve Hvl Hlau 0 ltac:(lia)) as HZF; pose proof (z_argv_bounds src0segs Ubsan_phdrs inp mbase Ubsan_init_pc sp brk rnd Hsp Hva Hve Hvl Hlau 0 ltac:(lia)) as HZB;
pose proof (str_bounds src0segs Ubsan_phdrs inp mbase Ubsan_init_pc sp brk rnd Hsp Hva Hve Hvl Hlau) as HSB; unfold SP_HI in HZF;
change (2^0) with 1; rewrite Z.mod_1_r; lia
| ].
all: clear B0.
all: idtac "PHASE E".
all: sym_run_with src0tbl_ok HS; clear regs2.
all: idtac "PHASE F".
all: lazymatch type of HS with st_ok_ecall _ ?E ?ss _ =>
sym_ecall_open HS; cbn [ms_mem pend_at] in HR;
lazymatch goal with Hregs : regs_ok _ _ ?regs, Hmem : mem_ok _ _ ?mem _, HG : facts_ok _ _ |- _ =>
eapply rzb_set_tid_first; [exact Hh | exact Hlz | rewrite (Hregs 17%bv); reflexivity | exact Htid | ];
intros tid Htid8; rewrite PID_MAX_ENVELOPE_val in Htid8;
assert (HA8 : env_agree 8%nat E (E_st sp inp mbase rnd tid))
by (split; [intros n Hn; do 8 (destruct n as [|n]; [reflexivity|]); lia | reflexivity]);
pose proof (st_ok_resume_mem src0segs 8%nat E (E_st sp inp mbase rnd tid) ss regs mem (SOff 8 0) tid (ss_mem ss)
(mkFacts ((8%nat, tid_fact) :: f_atoms (ss_facts ss)) (f_conds (ss_facts ss)) (f_alias (ss_facts ss)))
Hregs HA8 ltac:(vm_compute; reflexivity)
ltac:(cbn [sv_denot]; rewrite Z.add_0_r; apply Z_to_bv_bv_unsigned)
(mem_ok_agree src0segs 8%nat _ _ mem (ss_mem ss) HA8 ltac:(vm_compute; reflexivity) Hmem)
(facts_ok_add_atom _ _ 8%nat tid_fact
(facts_ok_agree 8%nat _ _ (ss_facts ss) HA8 ltac:(vm_compute; reflexivity) HG)
ltac:(unfold afact_ok, tid_fact; cbn [af_lo af_hi af_al2]; rewrite ews8;
change (2^0) with 1; rewrite Z.mod_1_r; lia))) as HS;
clear Hregs Hmem HG HA8; sym_norm HS;
assert (Hh' : m_halted (with_tid tid model) = None) by exact Hh;
assert (Hlz' : m_vm_lazy (with_tid tid model) = []) by exact Hlz
end
end.
all: idtac "PHASE G".
all: sym_run_to_with src0tbl_ok HS 0x19428.
all: sym_add_chunk_sem HS (@None nat) guard_data_chunk;
[ intros HCS; apply (guard_data_chunk_ok src0segs _ _ 0 GUARD RAND_DATOM);
[ cbn; lia
| exact (Forall_inv (Forall_inv_tail HCS))
| exact (Forall_inv HCS) ]
| ].
all: sym_run_to_with src0tbl_ok HS 0x1942c.
all: sym_add_chunk_sem HS (@None nat) canary_chunk;
[ intros HCS; apply (canary_chunk_ok src0segs _ _ 0 GUARD RAND_DATOM CANARY_ATOM);
[ cbn; lia
| reflexivity
| exact (Forall_inv (Forall_inv_tail HCS))
| exact (Forall_inv HCS)
| exact (Forall_inv (Forall_inv_tail (Forall_inv_tail HCS))) ]
| ].
all: idtac "PHASE H".
all: sym_run_to_with src0tbl_ok HS 0x132c0.
all: idtac "PHASE I".
all: lazymatch type of HS with st_ok _ ?E ?ss ?ms =>
apply (st_ok_clean_head src0segs E ss ms keep_zero) in HS;
apply (st_ok_prune src0segs E _ ms [] [0%nat]) in HS end.
all: lazymatch type of HS with st_ok _ ?E ?ss ?ms =>
apply (st_ok_clean_all src0segs E ss ms keep_main) in HS;
apply (st_ok_agree_pd src0segs (fun _ => true) (not_in FORGET) _ (E_main sp inp tid rnd)) in HS;
[ | apply E_st_main_agree | vm_compute; reflexivity ] end.
all: sym_norm HS.
all: apply st_ok_forget_rs in HS; sym_norm HS.
- change (st_ok src0segs (E_main sp inp tid rnd) (ss_main true) ms) in HS. exact (K ms tid Htid8 HS HR).
- change (st_ok src0segs (E_main sp inp tid rnd) (ss_main false) ms) in HS. exact (K ms tid Htid8 HS HR).
- change (st_ok src0segs (E_main sp inp tid rnd) (ss_main true) ms) in HS. exact (K ms tid Htid8 HS HR).
- change (st_ok src0segs (E_main sp inp tid rnd) (ss_main false) ms) in HS. exact (K ms tid Htid8 HS HR).
Qed.
End f.
Theorem src0_start_b : forall (two : bool) sp brk mbase rnd lim inp T,
valid_sp sp -> valid_argv (in_argv inp) -> valid_envp (in_envp inp) ->
entry_stack_fits sp (in_argv inp) (in_envp inp) ->
valid_launch inp -> entry_launch_ok_va Sv48 (mkEntry sp brk mbase rnd) inp ->
(if two then (2 <= length (in_argv inp))%nat else True) ->
(forall ms tid, 0 < bv_unsigned tid < 4194304 ->
st_ok src0segs (E_main sp inp tid rnd) (ss_main two) ms ->
runs_at (bv_unsigned sp) (ms_mem ms) (runs_main two sp inp rnd) ->
rzb src0segs (mkCfg ms (with_tid tid (with_vdso (Vdso.vdso_run_init (ed_vdso rnd))
  (init_model (segments_reserved src0segs) brk mbase sp lim inp)))) T) ->
rzb src0segs (init_config src0segs Ubsan_init_pc Ubsan_phdrs sp brk mbase rnd lim inp) T.
Proof.
intros two sp brk mbase rnd lim inp T Hsp Hva Hve Hfits Hvl Hlau Htwo K.
unfold init_config.
apply (src0_start_gen_b inp mbase sp brk rnd Hsp Hva Hve Hvl Hlau two);
[exact Htwo | reflexivity | reflexivity | reflexivity | exact K].
Qed.
