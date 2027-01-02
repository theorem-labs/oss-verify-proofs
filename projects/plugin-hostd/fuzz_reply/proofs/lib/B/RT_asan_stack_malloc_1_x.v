(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: lib/A/AF0s.v's runtime contract tfib_stack_malloc_at / stack_malloc1_contract
   (__asan_stack_malloc_1, FakeStack class 1) restated over a generic allocator invariant ARx with the ghost head set
   Hp threaded unchanged, by the method of lib/A/RT_asan_stack_malloc_0_x.v (the same restatement at class 0).
   rule 24: proves function __asan_stack_malloc_1 (ASan fake-stack allocator, class 1) at plugin-hostd/fuzz_reply's
   asan image ([0x3d2dc, 0x3d46c), pinned image sha256
   42c58610e125e0b47770217f7175ffe2f23ed5ee1399b3e81539eff364611d5a), in fs_iface form. Reuse search:
   `proof-index __asan_stack_malloc_0 __asan_stack_malloc_1` 2026-10-30T01:44:18Z, exit 0, verbatim in
   LOOKUP-ASM-stackmalloc.txt (sha256 531e6f2a43ce; internal record). Rule-24 check (read-only),
   narrowed to class 1: CONFIRM (live-heads index and lemma index: no x-form class-1 stack_malloc proof at fuzz_reply
   on any released branch, working-branch head or live head; the only class-1 declaration at reply is AF0s.v:515
   stack_malloc1_contract, AR form).
   Donors, all at a working branch (same blobs at its child,
   this file's base), none edited:
   - lib/A/AF0r.v (sha256 febfc4c8c555; internal record): the class-1 code table (CID 1, FS_ENTRY 0x3d2dc, fs_ranges, the symbolic
     phases r_A / r_C1 / r_C2 / r_C3, probe_loop, the region shapes), used here by Import;
   - lib/A/AF0s.v (sha256 7f5de6d9c2c9; internal record): the class-1 walk over cgif's AR (tfib_stack_malloc_at :35, stack_malloc1_contract
     :515); its proof text is the proof of tfib_stack_malloc1_at_x below (AF0s.v is not Required);
   - lib/A/RT_asan_stack_malloc_0_x.v (sha256 0b365cb89f92; internal record): the method. Every AR read of the walk is one field of
     FCiface.fs_iface (FCiface.v:131-175): am_wf's hints AF0s.v:58 (fi_hints), am_layout :62 (fi_layout), the
     ledger's image cover :63 (fi_img), am_tsd :107 (fi_tsd), tfib_const_lookup_sym :108-121 and rodata_ok :167
     (fi_const), am_cells on fs_cells :123 (fi_fs_cells), am_flags :225 (fi_flags), the two FakeStack items of
     am_areas :275 :280 (fi_area_F, fi_area_Fsh), astack_malloc_law_ok :468 (fi_malloc_law), al_stack :475
     (fi_stack), own_free_frame_shadow / own_free_frame / own_F_low :504-509. Its three class-free helpers
     img_cover_of_img, tfib_const_lookup_sym_c and rodata_ok_c are used by Require (module SM0X), not copied.
   Changes from AF0s.v's proof text, besides the fs_iface reads: the walk's post gets W_frame_x.v:775's
   image-presence conjunct (the walk only stores: each stored window is present after the call (PW) and every other
   byte is unchanged (MEQ), so a byte present before the call is present after it); the idtac probes are dropped;
   AF0s.v:294's `vm_compute in Hr; discriminate Hr` is `revert Hr; vm_compute; intros Hr; discriminate Hr` here
   (hazard #50); the walk is named tfib_stack_malloc1_at_x, so that it does not clash with class 0's
   tfib_stack_malloc_at_x when both files are Required.
   At the end: stack_malloc1_contract_pres_x (W_frame_x.astack_malloc_pres_x at class 1, the form a Theorem Labs lane's top_x
   takes as ASM1); stack_malloc1_contract_x (FCiface.v:56 astack_malloc_realizes_x, by
   W_frame_x.astack_malloc_pres_realizes_x); stack_malloc1_contract_of_x, whose statement is byte for byte AF0s.v:515's
   stack_malloc1_contract, from the twin at FCiface.AR_nohp with FCiface.fs_iface_AR (FCiface.v:185) and
   FCiface.astack_malloc_realizes_of_x (:208); and stack_malloc1_contract_cf / stack_malloc1_contract_pres_cf at
   ARx := ARcf tfibsegs B, with the fs_iface premise discharged from AR_laws_cf by FCifaceCf.fs_iface_ARcf
   (lib/A/FCifaceCf.v). *)
(* Modified by Theorem Labs, 2026-10-30 (a Theorem Labs lane): copied from lib/A/RT_asan_stack_malloc_1_x.v (a working branch) for fuzz_reply.asan-ubsan (image B), with lib/A/AF0r.v's class-1 table and walk helpers (same commit; Anthropic's two lines and its Modified by lines) as module SM1Tbl, AF0r's class-free items taken from lib/B/RT_asan_stack_malloc_0.v's SM0Tbl: the code addresses, the builtin_tls cells, the image end and the module paths changed. *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Port notes (a Theorem Labs lane): image B's (fuzz_reply.asan-ubsan) twin of lib/A's fs_iface form
   of __asan_stack_malloc_1 (FakeStack class 1, B 0x3d334): the walk tfib_stack_malloc1_at_x over a generic allocator
   invariant ARx with the ghost head set Hp threaded unchanged, ending in stack_malloc1_contract_pres_x
   (W_frame_x.astack_malloc_pres_x at class 1, the form B top_x's Hypothesis ASM1 takes), stack_malloc1_contract_x,
   stack_malloc1_contract_of_x and the _cf instances (fs_iface from AR_laws_cf by lib/B/FCifaceCf.fs_iface_ARcf).
   RULE 24: proves function __asan_stack_malloc_1 (plugin-hostd fuzz_reply image B, entry 0x3d334).
   `proof-index __asan_stack_malloc_1 0x3d334`: 0 released lemmas for both keys; second-agent
   check: CONFIRM (the 38 unreleased hits, in 5 distinct paths, are all statements or symbols; lib/B class-1 walk declarations: 0 in the lemma index of 26,196,451 declarations). REUSE = this port of the image-A walk of the same function.
   SOURCE: lib/A/RT_asan_stack_malloc_1_x.v (sha256 7fb8afe95433; internal record) and the
   class-1 code table it Imports, lib/A/AF0r.v (sha256 febfc4c8c555; internal record, the same). The walk's text is A's;
   only the items below move. Module paths lib.A -> lib.B (AB1v AE34 AF0l AF0m AF0x AE2y FCifaceCf W_frame_x
   RT_asan_stack_malloc_0_x -> YB1v YE34 YF0l YF0m YF0x YE2y and the lib/B files of those names).
   WHERE AF0r.v WENT (lib/B has no AF0r.v): its class-1 part is the module SM1Tbl IN THIS FILE, AF0r.v's text at B's
   addresses. Its class-free part is NOT copied: lib/B/RT_asan_stack_malloc_0.v's module SM0Tbl (A's
   RT_asan_stack_malloc_0.v's, whose items are AF0r.v's with the same text, checked item by item) already holds it,
   and this file Imports SM0Tbl, then SM1Tbl, so a name both define is SM1Tbl's. Taken from SM0Tbl: FS_WIN (208), TP,
   TSD, fsA_rodata / fsA_rodata_chk, aT aC aD aF aH, stkA rTSD rTP0 rTP8 rT rC rD, factsA, regsA, RUNTO RUN RG reg_is,
   add_fact st_ok_add_fact, aH2 aPOS aFLG aCNT aFF aSH, rFLG, idxC1, fetch_lit_fs, step_and_at, v_addiw_dec, the
   Ltacs ftac steplb1 svand, stack_malloc_inv, fs_probe_facts, combine_seq_nth, In_fs_cells_acells,
   env_agree_Ereg_app, val_mem_mod64, fs_probe_shift, aview_of_val_mem, hs_kept_gen; and the CODE TABLE: SM0Tbl.tbl_fs
   is B's twin of AF0r.v's class-1 table (its fs1_ranges on YE34.tbl_icpt, AF0r.v's fs_ranges at B's addresses: class
   1's 100 words 0x3d334 .. 0x3d4c0 among them) with class 0's 93 words added, so tbl_fs_ok, fs_phase, fs_phase_to and
   the symbolic runs are SM0Tbl's; class 1's runs never reach class 0's words. In SM1Tbl (class 1's own): CID,
   FS_ENTRY .. FS_SDSH, FS_N, FS_FLOFF, FS_B, FS_FROFF, FS_HOFF, rF, memA, ssA, eA, rFF, rSH, updC1, memC1 .. eC3_pc,
   fs_frames_cid, land_mask_N, v_and_mask, F_L* / D_L*, lkeep .. probe_loop, r_A .. r_C3, memA_windows .. rSH3_chunk,
   frame_addr_cid, flag_addr_cid.
   BYTES: bytecmp.py (sha256 1480ca2faea0; internal record) on the pinned binaries (A sha256 42c58610e125, B
   10ffb5f9202a): A 0x3d2dc vs B 0x3d334, 100 words, EQUAL-mod-pcrel (4 pc-relative, 0 real, 0 unmeasured): +0x18/+0x1c
   (TLS descriptor of fake_stack_tls, .got 0x9e6b0 -> 0x9ec30) and +0xb8/+0xbc (.got slot of
   __asan_option_detect_stack_use_after_return 0x9da28 -> 0x9dfa8); every jal pairs by symbol (the __tls_get_addr
   trampoline 0x42250, FakeStack::GC 0x3cd74, GetCurrentThread 0x5d6e0, MemToShadow 0x3d4c4,
   AsyncSignalSafeLazyInitFakeStack 0x5d954, in-function +0xd8 / +0xf4). The loop words at +0x94 are equal.
   RELOCATED, A -> B (class; source: B's symbol table and disassembly, lib/B tables):
   - code: FS_ENTRY 0x3d2dc -> 0x3d334 (__asan_stack_malloc_1+0; = YF0l Tfib_code class 1 = W_place
     WS_asan_stack_malloc_1), FS_LOOP 0x3d370 -> 0x3d3c8 (+0x94), FS_FOUND 0x3d3e8 -> 0x3d440 (+0x10c; its decimal
     250856 -> 250944 in probe_loop), FS_SDFF 0x3d414 -> 0x3d46c (+0x138), FS_SDSH 0x3d430 -> 0x3d488 (+0x154);
   - the code table, TP, TSD, fsA_rodata: SM0Tbl's (relocated there, lib/B/RT_asan_stack_malloc_0.v's header);
   - in the walk: the T+48 / T+56 cells 0x5d9ba8 -> 0x5da128 (builtin_tls+0x800), 0x5d9c84 -> 0x5da204
     (builtin_tls+0x8dc) (YF0m Tfib_const_sym AT 48 / AT 56); the image end 6270976 -> 6275072 (YF0x.TFIB_IMG_END
     0x5fc000) in the low-zone bounds and its eighth 783872 -> 784384.
   KEPT (no address): instruction words, sizes, counts, offsets (FS_N 8192, FS_FLOFF 0x5000, FS_B 128, FS_FROFF
   0x109000 = 1085440, FS_HOFF 8, 16960, 20480, 1441792), the ASan constants and 2148213784 (a lower bound on the low
   shadow, still below B's kLowShadowBeg + 0x5fc000 / 8). Everything else is A's text: see A's header for the
   method (every AR read of the walk is one fs_iface field; the walk also gives W_frame_x's image-presence conjunct). *)
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import
YK11 YK0h YK0i YK14 YK1b YK1a YK15 YK18 YK0k YK0s YK0n YP0n YK1d.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import
YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP08 YP03 YP04 YP0g YP01.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YN3v YI04.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YG0v.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YK04 YA0i YA0n YA0o YA0p YA0q.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import
YG00 YG0a YG01 YG0f YG0n YG0d YG0s YG0t YCe5.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.B Require Import YB1v YE34 YF0l YF0m YF0x YE2y.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YN32 YG0q YF0v.
Require OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable.FCiface.
Require OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable.YGcfNames.
Require OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable.YG0ncf.
Require OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable.YG0dcf.
Require OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.A.FCifaceCf.
Require OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.B.W_frame_x.
Require OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.B.RT_asan_stack_malloc_0_x.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.B Require RT_asan_stack_malloc_0.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YM05.
(* ---- module SM1Tbl: lib/A/AF0r.v's class-1 part, ported (header). The class-free items of AF0r.v that
   lib/B/RT_asan_stack_malloc_0.v's module SM0Tbl already holds, with the same text, are not copied: they are used by
   Import of SM0Tbl (listed in the header). Every item below is AF0r.v's text at B's class-1 addresses. ---- *)
Module SM1Tbl.
Import RT_asan_stack_malloc_0.SM0Tbl.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Set Warnings "-abstract-large-number".
Open Scope bv_scope.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section e. Context {fx : YK11.FPState} {rc : YM05.RunCeil}.
Definition CID : Z := 1.
Definition FS_ENTRY : Z := 0x3d334.
Definition FS_LOOP : Z := 0x3d3c8.
Definition FS_FOUND : Z := 0x3d440.
Definition FS_SDFF : Z := 0x3d46c.
Definition FS_SDSH : Z := 0x3d488.
Definition FS_N : Z := 8192.
Definition FS_FLOFF : Z := 0x5000.
Definition FS_B : Z := 128.
Definition FS_FROFF : Z := 0x109000.
Definition FS_HOFF : Z := 8.
Definition rF : YP09.region := YP09.mkRegion (Some aF) FS_HOFF 97 FS_HOFF (FS_HOFF + 8)
[YP09.mkChunk FS_HOFF (CVal 8 (SOff aH 0)); YP09.mkChunk 88 (CVal 8 (SLit 20)); YP09.mkChunk 96 (CVal 1 (SLit 0))].
Definition memA : smem := stkA :: rTSD :: rTP0 :: rTP8 :: rT :: rC :: rD :: rF :: map ro_region fsA_rodata.
Definition ssA : sstate := mkSS FS_ENTRY regsA memA None (mkFacts factsA [] []).
Definition eA : sstate := Eval vm_compute in fst (RUNTO FS_LOOP ssA).
Definition rFF : YP09.region := YP09.mkRegion (Some aFF) 0 FS_B 0 FS_B [].
Definition rSH : YP09.region := YP09.mkRegion (Some aSH) 0 (FS_B / 8) 0 (FS_B / 8) [].
Definition updC1 : list (bv 5 * sv) := [((12%bv : bv 5), SOff aH2 0); ((17%bv : bv 5), SOff aPOS 0); ((15%bv : bv 5), SOff aFLG 0); ((5%bv : bv 5), SLit 0); ((10%bv : bv 5), SOff aCNT 0)].
Definition memC1 : smem := nth 0 (ss_mem eA) stkA :: rFLG :: map (fun i => nth i (ss_mem eA) stkA) idxC1.
Definition preC1 : sstate := add_fact (mkSS FS_FOUND (sr_sets (ss_regs eA) updC1) memC1 None (ss_facts eA)) aPOS (mkAF 0 (FS_N - 1) 0).
Definition ssC1 : sstate := Eval vm_compute in preC1.
Lemma ssC1_eq : preC1 = ssC1. Proof. vm_compute. reflexivity. Qed.
Definition eC1 : sstate := Eval vm_compute in fst (RUN ssC1).
Definition stC1 : run_status := Eval vm_compute in snd (RUN ssC1).
Definition s1C1 : sv := Eval vm_compute in RG eC1 9.
Definition ffHI (hi : bool) : Z := if hi then CEIL_MAX - FS_B else kLowShadowBeg - FS_B.
Definition shHI (hi : bool) : Z := if hi then kHighShadowEnd - FS_B / 8 else kLowShadowEnd - FS_B / 8.
Definition memC2 : smem := nth 0 (ss_mem eC1) stkA :: rFF :: tl (ss_mem eC1).
Definition preC2 (hi : bool) : sstate := add_fact (mkSS (ss_pc eC1) (sr_sets (ss_regs eC1) [((9%bv : bv 5), SOff aFF 0)]) memC2 None (ss_facts eC1)) aFF (mkAF (ffLO hi) (ffHI hi) 0).
Definition ssC2H : sstate := Eval vm_compute in preC2 true.
Definition ssC2L : sstate := Eval vm_compute in preC2 false.
Definition ssC2 (hi : bool) : sstate := if hi then ssC2H else ssC2L.
Lemma ssC2_eq : forall hi, preC2 hi = ssC2 hi. Proof. intros [|]; vm_compute; reflexivity. Qed.
Definition eC2H : sstate := Eval vm_compute in fst (RUN ssC2H).
Definition stC2H : run_status := Eval vm_compute in snd (RUN ssC2H).
Definition eC2L : sstate := Eval vm_compute in fst (RUN ssC2L).
Definition stC2L : run_status := Eval vm_compute in snd (RUN ssC2L).
Definition eC2 (hi : bool) : sstate := if hi then eC2H else eC2L.
Definition stC2 (hi : bool) : run_status := if hi then stC2H else stC2L.
Definition a1C2 : sv := Eval vm_compute in RG eC2H 11.
Definition memC2e : smem := Eval vm_compute in ss_mem eC2H.
Lemma eC2_mem : forall hi, ss_mem (eC2 hi) = memC2e. Proof. intros [|]; vm_compute; reflexivity. Qed.
Definition memC3 : smem := nth 0 memC2e stkA :: rSH :: tl memC2e.
Definition preC3 (hi : bool) : sstate := add_fact (mkSS (ss_pc (eC2 hi)) (sr_sets (ss_regs (eC2 hi)) [((11%bv : bv 5), SOff aSH 0)]) memC3 None (ss_facts (eC2 hi))) aSH (mkAF (shLO hi) (shHI hi) 0).
Definition ssC3H : sstate := Eval vm_compute in preC3 true.
Definition ssC3L : sstate := Eval vm_compute in preC3 false.
Definition ssC3 (hi : bool) : sstate := if hi then ssC3H else ssC3L.
Lemma ssC3_eq : forall hi, preC3 hi = ssC3 hi. Proof. intros [|]; vm_compute; reflexivity. Qed.
Definition eC3H : sstate := Eval vm_compute in fst (RUN ssC3H).
Definition stC3H : run_status := Eval vm_compute in snd (RUN ssC3H).
Definition eC3L : sstate := Eval vm_compute in fst (RUN ssC3L).
Definition stC3L : run_status := Eval vm_compute in snd (RUN ssC3L).
Definition eC3 (hi : bool) : sstate := if hi then eC3H else eC3L.
Definition stC3 (hi : bool) : run_status := if hi then stC3H else stC3L.
Definition FS_RET : Z := Eval vm_compute in ss_pc eC3H.
Lemma eC3_pc : forall hi, ss_pc (eC3 hi) = FS_RET. Proof. intros [|]; vm_compute; reflexivity. Qed.
Lemma fs_frames_cid : fs_frames CID = FS_N. Proof. vm_compute. reflexivity. Qed.
Lemma land_mask_N : forall h, 0 <= h -> Z.land (h mod 2 ^ 64) (FS_N - 1) = h mod FS_N.
Proof.
intros h Hh. replace (FS_N - 1) with (Z.ones 13) by reflexivity. rewrite Z.land_ones by lia.
change FS_N with (2 ^ 13). rewrite <- (Z.mod_mod_divide h (2 ^ 64) (2 ^ 13)) by (first [exists (2 ^ (64 - 13)); reflexivity | lia]). reflexivity.
Qed.
Lemma v_and_mask : forall h, 0 <= h -> v_and (Z_to_bv 64 h) (Z_to_bv 64 (FS_N - 1)) = Z_to_bv 64 (h mod FS_N).
Proof.
intros h Hh. unfold v_and. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2 ^ 64).
rewrite (Z.mod_small (FS_N - 1)) by (unfold FS_N; lia). rewrite land_mask_N by exact Hh. reflexivity.
Qed.
End e.
Section g. Context {fx : YK11.FPState} {rc : YM05.RunCeil}.
Lemma F_L0 : fetch_word tfibsegs (Z_to_bv 64 (FS_LOOP + 0x0)) = Some (0x00e678b3%bv : bv 32). Proof. ftac. Qed.
Lemma D_L0 : decode_any (0x00e678b3%bv : bv 32) = Some (Op ALU_AND 17 12 14, 4%Z). Proof. vm_refl_bv. Qed.
Lemma F_L4 : fetch_word tfibsegs (Z_to_bv 64 (FS_LOOP + 0x4)) = Some (0x011687b3%bv : bv 32). Proof. ftac. Qed.
Lemma D_L4 : decode_any (0x011687b3%bv : bv 32) = Some (Op ALU_ADD 15 13 17, 4%Z). Proof. vm_refl_bv. Qed.
Lemma F_L8 : fetch_word tfibsegs (Z_to_bv 64 (FS_LOOP + 0x8)) = Some (0x0007c283%bv : bv 32). Proof. ftac. Qed.
Lemma D_L8 : decode_any (0x0007c283%bv : bv 32) = Some (Load SZ1 false 5 15 0, 4%Z). Proof. vm_refl_bv. Qed.
Lemma F_Lc : fetch_word tfibsegs (Z_to_bv 64 (FS_LOOP + 0xc)) = Some (0x06028663%bv : bv 32). Proof. ftac. Qed.
Lemma D_Lc : decode_any (0x06028663%bv : bv 32) = Some (Branch BC_EQ 5 0 108, 4%Z). Proof. vm_refl_bv. Qed.
Lemma F_L10 : fetch_word tfibsegs (Z_to_bv 64 (FS_LOOP + 0x10)) = Some (0xfff5051b%bv : bv 32). Proof. ftac. Qed.
Lemma F_L14 : fetch_word tfibsegs (Z_to_bv 64 (FS_LOOP + 0x14)) = Some (0x00160613%bv : bv 32). Proof. ftac. Qed.
Lemma F_L18 : fetch_word tfibsegs (Z_to_bv 64 (FS_LOOP + 0x18)) = Some (0xfe0514e3%bv : bv 32). Proof. ftac. Qed.
Section o.
Variables (live : list (Z * Z)) (FL : Z) (mem rom : word -> option byte).
Hypothesis HFL : 0 <= FL /\ FL + FS_N < 2 ^ 64.
Hypothesis Hflags : forall p, 0 <= p < FS_N -> rdn tfibsegs mem (Z_to_bv 64 (FL + p)) 1 = Some [Z_to_bv 8 (if mem_pos live CID p then 1 else 0)].
Definition lkeep (x : bv 5) : Prop := x <> 5%bv /\ x <> 10%bv /\ x <> 12%bv /\ x <> 15%bv /\ x <> 17%bv.
Definition lfin (regs : bvmap 5 word) (pc : word) (pos hint' : Z) : Prop :=
exists regs' c', msteps tfibsegs (mkst regs pc mem rom) (mkst regs' (Z_to_bv 64 FS_FOUND) mem rom)
/\ getr regs' 12 = Z_to_bv 64 (hint' - 1) /\ getr regs' 17 = Z_to_bv 64 pos /\ getr regs' 15 = Z_to_bv 64 (FL + pos)
/\ getr regs' 5 = Z_to_bv 64 0 /\ getr regs' 10 = Z_to_bv 64 c' /\ 1 <= c' <= FS_N
/\ forall x, lkeep x -> getr regs' x = getr regs x.
Lemma lfin_steps : forall regs pc regs2 pc2 pos hint',
msteps tfibsegs (mkst regs pc mem rom) (mkst regs2 pc2 mem rom) -> (forall x, lkeep x -> getr regs2 x = getr regs x) ->
lfin regs2 pc2 pos hint' -> lfin regs pc pos hint'.
Proof.
intros regs pc regs2 pc2 pos hint' Hms Hfr (regs' & c' & Hms' & A & Bq & C & D & E & G & K).
exists regs', c'. split; [eapply msteps_trans; [exact Hms | exact Hms']|]. split; [exact A|]. split; [exact Bq|]. split; [exact C|]. split; [exact D|]. split; [exact E|]. split; [exact G|].
intros x Hx. rewrite (K x Hx). apply Hfr. exact Hx.
Qed.
Lemma lfin_pc : forall regs (pc pc' : word) pos hint', bv_unsigned pc = bv_unsigned pc' -> lfin regs pc' pos hint' -> lfin regs pc pos hint'.
Proof. intros regs pc pc' pos hint' H Hf. replace pc with pc' by (apply bv_eq; symmetry; exact H). exact Hf. Qed.
Ltac frame :=
let x := fresh "x" in let Hx := fresh "Hkeep" in
intros x Hx; unfold lkeep in Hx; destruct Hx as (?&?&?&?&?); rewrite ?getr_other by assumption; reflexivity.
Lemma probe_loop : forall fuel h regs pos hint',
fs_probe fuel live CID h = Some (pos, hint') ->
getr regs 12 = Z_to_bv 64 h -> getr regs 14 = Z_to_bv 64 (FS_N - 1) -> getr regs 13 = Z_to_bv 64 FL ->
getr regs 10 = Z_to_bv 64 (Z.of_nat fuel) -> Z.of_nat fuel <= FS_N -> 0 <= h ->
lfin regs (Z_to_bv 64 (FS_LOOP + 0x0)) pos hint'.
Proof.
induction fuel as [|f IH]; intros h regs pos hint' Hp H12 H14 H13 H10 Hfuel Hh; [discriminate Hp|].
destruct HFL as [HFL0 HFL1]. assert (HN : FS_N = 8192) by reflexivity.
pose proof (Z.mod_pos_bound h FS_N ltac:(lia)) as Hm.
cbn [fs_probe] in Hp. rewrite fs_frames_cid in Hp.
pose proof (Hflags (h mod FS_N) Hm) as RD.
destruct (mem_pos live CID (h mod FS_N)) eqn:Hmp.
-
assert (Hf1 : (1 <= f)%nat) by (destruct f; [cbn in Hp; discriminate Hp | lia]).
eapply lfin_steps.
+ norm_pc.
svand F_L0 D_L0 (Z_to_bv 64 (h mod FS_N)); [rewrite (v_and_mask h Hh); reflexivity|].
sv F_L4 D_L4 (Z_to_bv 64 (FL + h mod FS_N)).
steplb1 F_L8 D_L8 RD.
stepbf F_Lc D_Lc.
stepiwv F_L10 D_L10 (Z_to_bv 64 (Z.of_nat f)) ltac:(gr; rwH; imm_norm; rewrite v_addiw_dec by lia; f_equal; lia).
sv F_L14 D_L14 (Z_to_bv 64 (h + 1)).
stepbt F_L18 D_L18.
apply mst_refl.
+ frame.
+ eapply lfin_pc; [| eapply (IH (h + 1))]; [vm_compute; reflexivity | exact Hp | gr; reflexivity | gr; exact H14 | gr; exact H13 | gr; reflexivity | lia | lia].
-
injection Hp as <- <-.
eexists _, (Z.of_nat (S f)). split.
+ norm_pc.
svand F_L0 D_L0 (Z_to_bv 64 (h mod FS_N)); [rewrite (v_and_mask h Hh); reflexivity|].
sv F_L4 D_L4 (Z_to_bv 64 (FL + h mod FS_N)).
steplb1 F_L8 D_L8 RD.
stepbt F_Lc D_Lc.
replace (Z_to_bv 64 FS_FOUND) with (250944%bv : bv 64) by (apply bv_eq; reflexivity). apply mst_refl.
+ split; [gr; rewrite H12; f_equal; lia|]. split; [gr; reflexivity|]. split; [gr; reflexivity|]. split; [gr; reflexivity|].
split; [gr; exact H10|]. split; [lia | frame].
Qed.
End o.
Lemma r_A : RUNTO FS_LOOP ssA = (eA, RS_running). Proof. vm_compute. reflexivity. Qed.
Lemma r_C1 : RUN ssC1 = (eC1, stC1). Proof. vm_compute. reflexivity. Qed.
Lemma r_C2 : forall hi, RUN (ssC2 hi) = (eC2 hi, stC2 hi). Proof. intros [|]; vm_compute; reflexivity. Qed.
Lemma r_C3 : forall hi, RUN (ssC3 hi) = (eC3 hi, stC3 hi). Proof. intros [|]; vm_compute; reflexivity. Qed.
Lemma memA_windows : forall E a, in_wrange E memA a ->
(bv_unsigned (ew E 2) + - FS_WIN <= a < bv_unsigned (ew E 2) + 0) \/ (bv_unsigned (ew E 35) + FS_HOFF <= a < bv_unsigned (ew E 35) + (FS_HOFF + 8)).
Proof.
intros E a Hin. destruct (in_wrange_windows E _ _ Hin) as (b & lo & hi & Ht & Hw).
vm_compute in Ht. repeat (destruct Ht as [Hq | Ht]; [injection Hq as <- <- <-; cbn [base_val] in Hw; first [left; exact Hw | right; exact Hw | exfalso; lia] |]). destruct Ht.
Qed.
Definition shapeA (ss : sstate) : bool :=
(ss_pc ss =? FS_LOOP) && reg_is ss 12 (SOff aH 0) && reg_is ss 14 (SLit (FS_N - 1)) && reg_is ss 13 (SOff aF FS_FLOFF) && reg_is ss 10 (SLit FS_N)
&& reg_is ss 9 (SOff aF 0) && reg_is ss 8 (SOff 2 0) && reg_is ss 2 (SOff 2 (-32)).
Lemma shapeA_ok : shapeA eA = true. Proof. vm_compute. reflexivity. Qed.
Lemma eA_atoms : ss_atoms_lt 37 eA = true. Proof. vm_compute. reflexivity. Qed.
Lemma C1_facts : ss_pc eC1 = FS_SDFF /\ reg_is eC1 9 s1C1 = true /\ ss_atoms_lt 43 eC1 = true /\ ss_resv eC1 = None /\
match stC1 with RS_stopped (SR_addr _) => True | _ => False end.
Proof. vm_compute. repeat split; reflexivity || exact I. Qed.
Lemma C2_facts : forall hi, ss_pc (eC2 hi) = FS_SDSH /\ reg_is (eC2 hi) 11 a1C2 = true /\ ss_atoms_lt 43 (eC2 hi) = true /\ ss_resv (eC2 hi) = None /\
match stC2 hi with RS_stopped (SR_addr _) => True | _ => False end.
Proof. intros [|]; vm_compute; repeat split; reflexivity || exact I. Qed.
Lemma stC2_match : forall hi (A : Type) (x y : A), match stC2 hi with RS_ecall => x | _ => y end = y. Proof. intros [|] A x y; reflexivity. Qed.
Lemma stC3_match : forall hi (A : Type) (x y : A), match stC3 hi with RS_ecall => x | _ => y end = y. Proof. intros [|] A x y; reflexivity. Qed.
Lemma eC2_split : forall hi, ss_mem (eC2 hi) = nth 0 (ss_mem (eC2 hi)) stkA :: tl (ss_mem (eC2 hi)). Proof. intros [|]; vm_compute; reflexivity. Qed.
Lemma C3_facts : forall hi, stC3 hi = RS_stopped (SR_jalr (SOff 1 0)) /\ ss_resv (eC3 hi) = None /\
forallb (fun r => reg_is (eC3 hi) r (SOff (Z.to_nat r) 0)) [1; 2; 3; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27] = true /\
reg_is (eC3 hi) 10 (SOff aFF 0) = true /\ reg_is (eC3 hi) 4 (SLit TP) = true.
Proof. intros [|]; vm_compute; repeat split; reflexivity. Qed.
Lemma s1C1_eq : s1C1 = SAlu ALU_ADD (SOff aF 1085440) (SAlu ALU_SLL (SOff aPOS 0) (SLit 7)). Proof. vm_compute. reflexivity. Qed.
Lemma a1C2_eq : a1C2 = SAlu ALU_ADD (SAlu ALU_ADD (SLit SHADOW_OFF) (SAlu ALU_SRL (SOff aFF 0) (SLit 3))) (SLit 0). Proof. vm_compute. reflexivity. Qed.
Lemma s1C1_denot : forall E F pos, bv_unsigned (ew E aF) = F -> bv_unsigned (ew E aPOS) = pos -> 0 <= F -> 0 <= pos ->
F + FS_FROFF + pos * FS_B < 2 ^ 64 -> sv_denot E s1C1 = Z_to_bv 64 (F + FS_FROFF + pos * FS_B).
Proof.
intros E F pos HF Hp HF0 Hp0 Hhi. rewrite <- (Z_to_bv_bv_unsigned 64 (sv_denot E s1C1)). f_equal.
change (bv_unsigned (sv_denot E s1C1)) with (U E s1C1). rewrite (U_zev E s1C1) by (vm_compute; reflexivity).
rewrite s1C1_eq. cbn [zev zalu_raw]. unfold rho_of. rewrite HF, Hp, Z.add_0_r. change (Z.land (zcanon 7) 63) with 7.
unfold FS_FROFF, FS_B in *. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 7) with 128.
rewrite (zcanon_small pos) by lia. rewrite (zcanon_small (pos * 128)) by lia. rewrite (zcanon_small (F + 1085440)) by lia. apply zcanon_small. lia.
Qed.
Lemma a1C2_denot : forall E FF, bv_unsigned (ew E aFF) = FF -> 0 <= FF < 2 ^ 64 -> sv_denot E a1C2 = Z_to_bv 64 (SHADOW_OFF + FF / 8).
Proof.
intros E FF HFF Hr. rewrite <- (Z_to_bv_bv_unsigned 64 (sv_denot E a1C2)). f_equal.
change (bv_unsigned (sv_denot E a1C2)) with (U E a1C2). rewrite (U_zev E a1C2) by (vm_compute; reflexivity).
rewrite a1C2_eq. cbn [zev zalu_raw]. unfold rho_of. rewrite HFF, !Z.add_0_r. change (Z.land (zcanon 3) 63) with 3. change (zcanon SHADOW_OFF) with SHADOW_OFF.
rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHADOW_OFF.
pose proof (Z.div_pos FF 8 ltac:(lia) ltac:(lia)). pose proof (Z.div_lt_upper_bound FF 8 (2 ^ 61) ltac:(lia) ltac:(lia)).
rewrite (zcanon_small FF) by lia. rewrite (zcanon_small (FF / 8)) by lia. rewrite (zcanon_small (2147450880 + FF / 8)) by lia. apply zcanon_small. lia.
Qed.
Lemma memC1_windows : forall E a, in_wrange E (ss_mem ssC1) a ->
(bv_unsigned (ew E 2) + - FS_WIN <= a < bv_unsigned (ew E 2) + 0) \/ (bv_unsigned (ew E 39) + 0 <= a < bv_unsigned (ew E 39) + 1) \/
(bv_unsigned (ew E 35) + FS_HOFF <= a < bv_unsigned (ew E 35) + (FS_HOFF + 8)).
Proof.
intros E a Hin. destruct (in_wrange_windows E _ _ Hin) as (b & lo & hi & Ht & Hw).
vm_compute in Ht. repeat (destruct Ht as [Hq | Ht]; [injection Hq as <- <- <-; cbn [base_val] in Hw; first [left; exact Hw | right; left; exact Hw | right; right; exact Hw | exfalso; lia] |]). destruct Ht.
Qed.
Lemma memC2_windows : forall hi E a, in_wrange E (ss_mem (ssC2 hi)) a ->
(bv_unsigned (ew E 2) + - FS_WIN <= a < bv_unsigned (ew E 2) + 0) \/ (bv_unsigned (ew E 41) + 0 <= a < bv_unsigned (ew E 41) + FS_B) \/
(bv_unsigned (ew E 39) + 0 <= a < bv_unsigned (ew E 39) + 1) \/ (bv_unsigned (ew E 35) + FS_HOFF <= a < bv_unsigned (ew E 35) + (FS_HOFF + 8)).
Proof.
intros zhi E a Hin. destruct (in_wrange_windows E _ _ Hin) as (b & lo & hi & Ht & Hw).
destruct zhi; vm_compute in Ht; repeat (destruct Ht as [Hq | Ht]; [injection Hq as <- <- <-; cbn [base_val] in Hw; first [left; exact Hw | right; left; exact Hw | right; right; left; exact Hw | right; right; right; exact Hw | exfalso; lia] |]); destruct Ht.
Qed.
Lemma memC3_windows : forall hi E a, in_wrange E (ss_mem (ssC3 hi)) a ->
(bv_unsigned (ew E 2) + - FS_WIN <= a < bv_unsigned (ew E 2) + 0) \/ (bv_unsigned (ew E 42) + 0 <= a < bv_unsigned (ew E 42) + FS_B / 8) \/
(bv_unsigned (ew E 41) + 0 <= a < bv_unsigned (ew E 41) + FS_B) \/
(bv_unsigned (ew E 39) + 0 <= a < bv_unsigned (ew E 39) + 1) \/ (bv_unsigned (ew E 35) + FS_HOFF <= a < bv_unsigned (ew E 35) + (FS_HOFF + 8)).
Proof.
intros zhi E a Hin. destruct (in_wrange_windows E _ _ Hin) as (b & lo & hi & Ht & Hw).
destruct zhi; vm_compute in Ht; repeat (destruct Ht as [Hq | Ht]; [injection Hq as <- <- <-; cbn [base_val] in Hw; first [left; exact Hw | right; left; exact Hw | right; right; left; exact Hw | right; right; right; left; exact Hw | right; right; right; right; exact Hw | exfalso; lia] |]); destruct Ht.
Qed.
Definition rSTK3 : YP09.region := Eval vm_compute in nth 0 (ss_mem eC3H) stkA.
Definition rSH3 : YP09.region := Eval vm_compute in nth 1 (ss_mem eC3H) stkA.
Definition rFF3 : YP09.region := Eval vm_compute in nth 2 (ss_mem eC3H) stkA.
Definition rFLG3 : YP09.region := Eval vm_compute in nth 3 (ss_mem eC3H) stkA.
Definition rF3 : YP09.region := Eval vm_compute in nth 4 (ss_mem eC3H) stkA.
Lemma eC3_regions : forall hi, nth_error (ss_mem (eC3 hi)) 0 = Some rSTK3 /\ nth_error (ss_mem (eC3 hi)) 1 = Some rSH3 /\ nth_error (ss_mem (eC3 hi)) 2 = Some rFF3 /\
nth_error (ss_mem (eC3 hi)) 3 = Some rFLG3 /\ nth_error (ss_mem (eC3 hi)) 4 = Some rF3.
Proof. intros [|]; vm_compute; repeat split; reflexivity. Qed.
Lemma rSTK3_shape : YP09.r_base rSTK3 = Some 2%nat /\ YP09.r_wlo rSTK3 = - FS_WIN /\ YP09.r_whi rSTK3 = 0. Proof. vm_compute. repeat split; reflexivity. Qed.
Lemma rSH3_shape : YP09.r_base rSH3 = Some aSH /\ YP09.r_wlo rSH3 = 0 /\ YP09.r_whi rSH3 = FS_B / 8 /\
forall j, (j < 2)%nat -> nth_error (YP09.r_chunks rSH3) j = Some (YP09.mkChunk (FS_B / 8 - 8 - 8 * Z.of_nat j) (CVal 8 (SLit 0))).
Proof. vm_compute. repeat split; try reflexivity. intros j Hj. do 2 (destruct j as [|j]; [reflexivity|]). lia. Qed.
Lemma rFF3_shape : YP09.r_base rFF3 = Some aFF /\ YP09.r_wlo rFF3 = 0 /\ YP09.r_whi rFF3 = FS_B /\
nth_error (YP09.r_chunks rFF3) 0 = Some (YP09.mkChunk (FS_B - 8) (CVal 8 (SOff aFLG 0))).
Proof. vm_compute. repeat split; reflexivity. Qed.
Lemma rFLG3_shape : YP09.r_base rFLG3 = Some aFLG /\ YP09.r_wlo rFLG3 = 0 /\ YP09.r_whi rFLG3 = 1 /\
nth_error (YP09.r_chunks rFLG3) 0 = Some (YP09.mkChunk 0 (CVal 1 (SLit 1))).
Proof. vm_compute. repeat split; reflexivity. Qed.
Lemma rF3_shape : YP09.r_base rF3 = Some aF /\ YP09.r_wlo rF3 = FS_HOFF /\ YP09.r_whi rF3 = FS_HOFF + 8 /\
nth_error (YP09.r_chunks rF3) 0 = Some (YP09.mkChunk FS_HOFF (CVal 8 (SOff aH2 1))).
Proof. vm_compute. repeat split; reflexivity. Qed.
Lemma rSH3_chunk : forall q, 0 <= q < 2 -> In (YP09.mkChunk (8 * q) (CVal 8 (SLit 0))) (YP09.r_chunks rSH3).
Proof.
intros q Hq.
assert (Hc : exists j, (j < 2)%nat /\ q = 2 - 1 - Z.of_nat j) by (exists (Z.to_nat (2 - 1 - q)); split; lia).
destruct Hc as (j & Hj & ->). pose proof (proj2 (proj2 (proj2 rSH3_shape)) j Hj) as X.
replace (8 * (2 - 1 - Z.of_nat j)) with (FS_B / 8 - 8 - 8 * Z.of_nat j) by (change (FS_B / 8) with 16; lia).
exact (nth_error_In _ _ X).
Qed.
Lemma frame_addr_cid : forall ly pos, frame_addr ly CID pos = ly_F ly + FS_FROFF + pos * FS_B.
Proof. intros ly pos. unfold frame_addr, fs_frame_off, FS_FROFF, kFakeFramesOff, CID. change (Z.shiftl 1 kStackSizeLog) with 1048576. change (fs_frame_bytes 1) with FS_B. unfold FS_B. lia. Qed.
Lemma flag_addr_cid : forall ly pos, flag_addr ly CID pos = ly_F ly + FS_FLOFF + pos.
Proof. intros ly pos. unfold flag_addr, fs_flag_off, FS_FLOFF, kFakeFlagsOff, CID. change (fs_flags_off 1) with (20480 - 4096). lia. Qed.
End g.
End SM1Tbl.
(* SM0Tbl first, then SM1Tbl: a name both modules define resolves to the class-1 one *)
Import RT_asan_stack_malloc_0.SM0Tbl.
Import SM1Tbl.
Import ListNotations.
Local Unset Lia Cache. Local Unset Nia Cache.
Local Ltac ceil := try (let H := fresh "CR" in let H2 := fresh "CR" in pose proof (proj1 (@YG0f.ASAN_CEIL_range _)) as H; pose proof H as H2; unfold YG0f.ASAN_CEIL in H2).
Local Set Warnings "-abstract-large-number".
Local Open Scope bv_scope.
Local Open Scope Z_scope.
(* the donor walk ran with Zify's euclidean flag OFF (A's AF0s.v:29, AF0r.v:28; SM1Tbl above); the same here, local to this file *)
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Module FCI := OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable.FCiface.
Module CFN := OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable.YGcfNames.
Module NCF := OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable.YG0ncf.
Module DCF := OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable.YG0dcf.
Module FCC := OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.A.FCifaceCf.
Module WFX := OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.B.W_frame_x.
Module SM0X := OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.B.RT_asan_stack_malloc_0_x.

Section d. Context {fx : YK11.FPState} {rc : YM05.RunCeil}.
Section f.
Variable B : asyms.
Variable ARx : alayout -> astate -> list Z -> world tfibsegs -> (word -> option byte) -> Model -> Prop.
Hypothesis FI : FCI.fs_iface tfibsegs B ARx.
Hypothesis TB : TfibSyms B.
Theorem tfib_stack_malloc1_at_x : forall ly S hps (W : world tfibsegs) regs mem md pos S',
FCI.ecall_pre_x tfibsegs B ARx ly S hps W regs mem md ->
count_cid CID (frames S) < fs_frames CID ->
apath (stack_malloc CID S) [] (PFake CID pos, S') ->
SRr tfibsegs W (cfg_at tfibsegs FS_ENTRY regs mem md)
(fun W' c' => W' = W /\ exists regs' mem' md',
c' = cfg_at tfibsegs (raZ regs) regs' mem' md' /\
ARx ly S' hps W mem' md' /\ aregs_preserved regs regs' /\ same_but_materialized md md' /\
getr regs' 10 = w64 (frame_addr ly CID pos) /\
zero_shadow (aview tfibsegs (w_H W) mem') SHADOW_OFF (frame_addr ly CID pos) (fs_frame_bytes CID) /\
rdword (aview tfibsegs (w_H W) mem') (frame_addr ly CID pos + fs_frame_bytes CID - 8) = Some (flag_addr ly CID pos) /\
(forall a, frame_addr ly CID pos <= a < frame_addr ly CID pos + fs_frame_bytes CID -> apresent (w_H W) mem' a) /\
(forall a, 0 <= a < 2 ^ 64 -> ~ aowned B ly S a -> ~ aowned B ly S' a -> ~ (spZ regs - ESTACK <= a < spZ regs) ->
aview tfibsegs (w_H W) mem' a = aview tfibsegs (w_H W) mem a) /\
(forall a, spZ regs - ESTACK <= a < spZ regs -> apresent (w_H W) mem' a) /\
(forall a, YG0d.in_img tfibsegs a -> apresent (w_H W) mem a -> apresent (w_H W) mem' a)).
Proof.
intros ly S hps W regs mem md pos S' HPRE Hcnt Hpath.
pose proof HPRE as (HAR & Hra & Hal16 & Hslo & Htop & HpresE & Hgp & Htp). unfold ESTACK in Hslo, HpresE.
pose proof YF0x.Hwx_tfa as Hwx.
destruct (stack_malloc_inv CID S pos S' Hpath) as (hint' & Hprobe & HS'eq).
set (hints := fs_hint (st_fs S)) in *. set (live := fs_live (st_fs S)) in *. set (hint := znth 0 CID hints) in *.
assert (HNN : fs_frames CID = FS_N) by exact fs_frames_cid. assert (HN : FS_N = 8192) by reflexivity.
(* the fs_iface fields this walk reads (FCiface.v:131-175), in place of cgif's ARm part M := proj1 HAR (AF0s.v:57) *)
pose proof (FCI.fi_const _ _ _ FI ly S hps W mem md HAR) as CONST. pose proof (FCI.fi_fs_cells _ _ _ FI ly S hps W mem md HAR) as FSC.
pose proof (FCI.fi_flags _ _ _ FI ly S hps W mem md HAR) as FLGS.
pose proof (FCI.fi_area_F _ _ _ FI ly S hps W mem md HAR) as ARF. pose proof (FCI.fi_area_Fsh _ _ _ FI ly S hps W mem md HAR) as ARFsh.
pose proof (FCI.fi_hints _ _ _ FI ly S hps W mem md HAR) as [Hlen Hpos0]. fold hints in Hlen, Hpos0.
assert (Hh0 : 0 <= hint).
{ unfold hint, znth. destruct (Nat.lt_ge_cases (Z.to_nat CID) (length hints)) as [L|L]; [exact (proj1 (Forall_forall _ _) Hpos0 _ (nth_In _ 0 L)) | rewrite nth_overflow by exact L; lia]. }
destruct (fs_probe_facts _ _ _ _ _ _ Hprobe ltac:(rewrite HNN, HN; lia)) as (Hfree & Hposr & Hhh & Hposeq). rewrite HNN in Hposr, Hposeq.
pose proof (FCI.fi_layout _ _ _ FI ly S hps W mem md HAR) as HLY. pose proof (lo_top ly HLY) as (Lbot & Ltop & _ & Lhi & _ & _ & Lbeg). unfold kHighMemBeg, kHighMemEnd in Lbeg, Lhi.
pose proof (SM0X.img_cover_of_img ly (fun sg Hsg => FCI.fi_img _ _ _ FI ly S hps W mem md sg HAR Hsg)) as IMG.
assert (ZI : forall e, In e (owned_extents ly) -> zone3 (fst e) (snd e)).
{ intros e Hex. pose proof (proj1 (Forall_forall _ _) (lo_app ly HLY) e Hex) as IA. cbv beta in IA.
assert (D9 : zdisjoint e (ly_img ly)).
{ pose proof (lo_disj ly HLY) as PD.
exact (pairwise_In zdisjoint (static_extents ly) e (ly_img ly) (owned_extents ly ++ [(ly_stk_lo ly, ly_stk_hi ly - ly_stk_lo ly)]) [ly_img ly]
ltac:(unfold static_extents; rewrite <- app_assoc; reflexivity) PD ltac:(apply in_app_iff; left; exact Hex) ltac:(left; reflexivity)). }
assert (SZ : 0 <= snd e).
{ unfold owned_extents in Hex. cbn [In] in Hex. decompose [or] Hex; subst; cbn [snd];
unfold kPrimResvSize, kPtrArrayResv, kThreadObjSize, kFakeStackSize, kNodesBlockSize, kStoreBlockSize; lia. }
exact (zone3_intro ly (fst e) (snd e) IMG SZ IA ltac:(destruct e; exact D9)). }
pose proof (ZI (ly_T ly, kThreadObjSize) ltac:(unfold owned_extents; cbn; tauto)) as (HT1 & HT2 & HTz).
pose proof (ZI (ly_F ly, kFakeStackSize) ltac:(unfold owned_extents; cbn; tauto)) as (HF1 & HF2 & HFz).
pose proof (ZI (ly_C ly, 256) ltac:(unfold owned_extents; cbn; tauto)) as (HC1 & HC2 & HCz).
pose proof (ZI (ly_D ly, 4096) ltac:(unfold owned_extents; cbn; tauto)) as (HD1 & HD2 & HDz).
cbn [fst snd] in HT1, HT2, HTz, HF1, HF2, HFz, HC1, HC2, HCz, HD1, HD2, HDz.
ceil; unfold ASAN_CEIL, kThreadObjSize, kFakeStackSize in HT1, HT2, HF1, HF2, HC1, HC2, HD1, HD2.
unfold zone3cases, TFIB_IMG_LO, TFIB_IMG_END, kLowShadowBeg, kHighMemBeg, ASAN_CEIL, kThreadObjSize, kFakeStackSize in HTz, HFz, HCz, HDz.
assert (ZONE : exists hi : bool, if hi then 17594333495296 <= ly_F ly /\ ly_F ly + 11571200 <= alloc_ceiling else 6275072 <= ly_F ly /\ ly_F ly + 11571200 <= 2147446784).
{ destruct HFz as [X|[X|X]]; [exfalso; clear - X HF1; lia | exists false; exact X | exists true; exact X]. }
destruct ZONE as [hi HZ].
clear HF1 HF2. assert (HF1 : 6275072 <= ly_F ly) by (clear - HZ; destruct hi; lia).
assert (HF2 : ly_F ly + 11571200 <= 140737479966720) by (clear - HZ; destruct hi; [ceil; lia | lia]).
assert (CE : alloc_ceiling <= 140737479966720) by (ceil; lia).
apply (fun X => Z.le_trans _ _ _ X CE) in HT2. apply (fun X => Z.le_trans _ _ _ X CE) in HC2. apply (fun X => Z.le_trans _ _ _ X CE) in HD2.
pose proof (lo_T_al ly HLY) as HTal. pose proof (lo_F_al ly HLY) as HFal. pose proof (lo_D_al ly HLY) as HDal. pose proof (lo_C_al ly HLY) as HCal.
unfold page_aligned in HTal, HFal, HDal.
pose proof (lo_disj ly HLY) as PW. unfold static_extents, owned_extents in PW. cbn [app pairwise] in PW.
destruct PW as (_ & _ & PWT & PWF & _ & _ & PWC & PWD & _).
assert (DTF : zdisjoint (ly_T ly, kThreadObjSize) (ly_F ly, kFakeStackSize)) by (exact (Forall_inv PWT)).
assert (DTC : zdisjoint (ly_T ly, kThreadObjSize) (ly_C ly, 256)) by (exact (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail PWT))))).
assert (DTD : zdisjoint (ly_T ly, kThreadObjSize) (ly_D ly, 4096)) by (exact (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail PWT)))))).
assert (DTS : zdisjoint (ly_T ly, kThreadObjSize) (ly_stk_lo ly, ly_stk_hi ly - ly_stk_lo ly)) by (exact (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail PWT))))))).
assert (DFC : zdisjoint (ly_F ly, kFakeStackSize) (ly_C ly, 256)) by (exact (Forall_inv (Forall_inv_tail (Forall_inv_tail PWF)))).
assert (DFD : zdisjoint (ly_F ly, kFakeStackSize) (ly_D ly, 4096)) by (exact (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail PWF))))).
assert (DFS : zdisjoint (ly_F ly, kFakeStackSize) (ly_stk_lo ly, ly_stk_hi ly - ly_stk_lo ly)) by (exact (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail PWF)))))).
assert (DCD : zdisjoint (ly_C ly, 256) (ly_D ly, 4096)) by (exact (Forall_inv PWC)).
assert (DCS : zdisjoint (ly_C ly, 256) (ly_stk_lo ly, ly_stk_hi ly - ly_stk_lo ly)) by (exact (Forall_inv (Forall_inv_tail PWC))).
assert (DDS : zdisjoint (ly_D ly, 4096) (ly_stk_lo ly, ly_stk_hi ly - ly_stk_lo ly)) by (exact (Forall_inv PWD)).
clear PWT PWF PWC PWD. unfold zdisjoint, kThreadObjSize, kFakeStackSize in DTF, DTC, DTD, DTS, DFC, DFD, DFS, DCD, DCS, DDS. cbn [fst snd] in DTF, DTC, DTD, DTS, DFC, DFD, DFS, DCD, DCS, DDS.
set (T := ly_T ly) in *. set (C := ly_C ly) in *. set (D := ly_D ly) in *. set (F := ly_F ly) in *.
set (sp0 := spZ regs) in *. set (H := w_H W) in *.
assert (Hsp44 : 2 ^ 44 <= sp0 <= 2 ^ 47) by (clear - Hslo Htop Lbeg Lhi; lia).
assert (HTPv : as_tp B = TP) by (rewrite (ts_tp B TB); reflexivity).
assert (HTSDv : ly_tsd ly = TSD) by (rewrite (FCI.fi_tsd _ _ _ FI ly S hps W mem md HAR), (ts_tsd B TB); reflexivity).
assert (VT0 : val_mem tfibsegs (mrestrict H mem) TP 8 F).
{ pose proof (SM0X.tfib_const_lookup_sym_c B TB ly H mem (ATp 0) 8 (AF 0) CONST ltac:(vm_compute; reflexivity)) as V. cbn [aeval] in V. rewrite HTPv, !Z.add_0_r in V. exact V. }
assert (VT8 : val_mem tfibsegs (mrestrict H mem) (TP + 8) 8 D).
{ pose proof (SM0X.tfib_const_lookup_sym_c B TB ly H mem (ATp 8) 8 (AD 0) CONST ltac:(vm_compute; reflexivity)) as V. cbn [aeval] in V. rewrite HTPv, !Z.add_0_r in V. exact V. }
assert (VD24 : val_mem tfibsegs (mrestrict H mem) (D + 24) 8 TP).
{ pose proof (SM0X.tfib_const_lookup_sym_c B TB ly H mem (AD 24) 8 (ATp 0) CONST ltac:(vm_compute; reflexivity)) as V. cbn [aeval] in V. rewrite HTPv, !Z.add_0_r in V. exact V. }
assert (VTSD : val_mem tfibsegs (mrestrict H mem) TSD 8 C).
{ pose proof (SM0X.tfib_const_lookup_sym_c B TB ly H mem (ATsd 0) 8 (AC 0) CONST ltac:(vm_compute; reflexivity)) as V. cbn [aeval] in V. rewrite HTSDv, !Z.add_0_r in V. exact V. }
assert (VC152 : val_mem tfibsegs (mrestrict H mem) (C + 152) 8 T).
{ pose proof (SM0X.tfib_const_lookup_sym_c B TB ly H mem (AC 152) 8 (AT 0) CONST ltac:(vm_compute; reflexivity)) as V. cbn [aeval] in V. rewrite !Z.add_0_r in V. exact V. }
assert (VT48 : val_mem tfibsegs (mrestrict H mem) (T + 48) 8 0x5da128).
{ pose proof (SM0X.tfib_const_lookup_sym_c B TB ly H mem (AT 48) 8 (ANum 0x5da128) CONST ltac:(vm_compute; reflexivity)) as V. cbn [aeval] in V. exact V. }
assert (VT56 : val_mem tfibsegs (mrestrict H mem) (T + 56) 8 0x5da204).
{ pose proof (SM0X.tfib_const_lookup_sym_c B TB ly H mem (AT 56) 8 (ANum 0x5da204) CONST ltac:(vm_compute; reflexivity)) as V. cbn [aeval] in V. exact V. }
assert (CELL : forall e (ww : nat) z, In (ACell e ww (AV (ANum z))) (fs_cells S) -> val_mem tfibsegs (mrestrict H mem) (aeval B ly e) ww z).
{ intros e ww z Hin. pose proof (cell_holds_val_mem B ly H mem e ww (ANum z) (proj1 (Forall_forall _ _) FSC _ Hin)) as V. exact V. }
assert (VF88 : val_mem tfibsegs (mrestrict H mem) (F + 88) 8 20) by (exact (CELL (AF 88) 8%nat 20 ltac:(left; reflexivity))).
assert (VF96 : val_mem tfibsegs (mrestrict H mem) (F + 96) 1 0) by (exact (CELL (AF 96) 1%nat 0 ltac:(right; left; reflexivity))).
assert (VFH : val_mem tfibsegs (mrestrict H mem) (F + FS_HOFF) 8 hint).
{ refine (CELL (AF FS_HOFF) 8%nat hint _). right; right. unfold fs_cells.
change (AF FS_HOFF) with (AF (8 * Z.of_nat 1%nat)). unfold hint, znth. change (Z.to_nat CID) with 1%nat.
apply (in_map (fun iv : nat * Z => z8 (AF (8 * Z.of_nat (fst iv))) (snd iv)) _ (1%nat, nth 1 hints 0)).
fold hints. rewrite <- Hlen. apply (combine_seq_nth hints 0 0 1). lia. }
set (hm := hint mod 2 ^ 64). assert (Hhm : 0 <= hm < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
assert (VFH' : val_mem tfibsegs (mrestrict H mem) (F + FS_HOFF) 8 hm) by (exact (val_mem_mod64 _ _ _ VFH)).
assert (Hprobe' : fs_probe (Z.to_nat FS_N) live CID hm = Some (pos, hm + (hint' - hint))).
{ rewrite <- HNN. apply (fs_probe_shift _ _ _ hint); [rewrite HNN; lia | | exact Hprobe].
rewrite HNN. subst hm. change FS_N with (2 ^ 13). rewrite <- (Z.mod_mod_divide hint (2 ^ 64) (2 ^ 13)) by (first [exists (2 ^ (64 - 13)); reflexivity | lia]). reflexivity. }
set (E := Ereg regs [w64 T; w64 C; w64 D; w64 F; w64 hm]).
assert (EEreg : forall i (r : bv 5), Z.of_nat i = bv_unsigned r -> ew E i = getr regs r) by (intros; subst E; apply ew_Ereg_nat; assumption).
assert (E2 : bv_unsigned (ew E 2) = sp0) by (rewrite (EEreg 2%nat 2%bv eq_refl); reflexivity).
assert (E32 : ew E 32 = w64 T) by (subst E; exact (ew_Ereg_extra regs _ 0)).
assert (E33 : ew E 33 = w64 C) by (subst E; exact (ew_Ereg_extra regs _ 1)).
assert (E34 : ew E 34 = w64 D) by (subst E; exact (ew_Ereg_extra regs _ 2)).
assert (E35 : ew E 35 = w64 F) by (subst E; exact (ew_Ereg_extra regs _ 3)).
assert (E36 : ew E 36 = w64 hm) by (subst E; exact (ew_Ereg_extra regs _ 4)).
assert (U32 : bv_unsigned (ew E 32) = T) by (rewrite E32; apply unsigned_lit_small; lia).
assert (U33 : bv_unsigned (ew E 33) = C) by (rewrite E33; apply unsigned_lit_small; lia).
assert (U34 : bv_unsigned (ew E 34) = D) by (rewrite E34; apply unsigned_lit_small; lia).
assert (U35 : bv_unsigned (ew E 35) = F) by (rewrite E35; apply unsigned_lit_small; lia).
assert (U36 : bv_unsigned (ew E 36) = hm) by (rewrite E36; apply unsigned_lit_small; lia).
assert (DEN : forall n c z, bv_unsigned (ew E n) = z -> 0 <= z + c < 2 ^ 64 -> sv_denot E (SOff n c) = Z_to_bv 64 (z + c)).
{ intros n c z Hn Hr. cbn [sv_denot]. rewrite Hn. reflexivity. }
assert (DEN0 : forall n z, bv_unsigned (ew E n) = z -> 0 <= z < 2 ^ 64 -> sv_denot E (SOff n 0) = Z_to_bv 64 z).
{ intros n z Hn Hr. cbn [sv_denot]. rewrite Hn, Z.add_0_r. reflexivity. }
assert (HS0 : st_ok tfibsegs E ssA (restrict H (mkst regs (Z_to_bv 64 FS_ENTRY) mem (seg_rom tfibsegs)))).
{ rewrite restrict_mkst_fx. unfold ssA.
apply (st_ok_regs tfibsegs E (mkSS FS_ENTRY sr_atoms memA None (mkFacts factsA [] [])) _ regsA).
2:{ apply reg_cases_lit. intros r Hr. cbv [all_regs In] in Hr.
repeat (destruct Hr as [<-|Hr]; [
match goal with |- sv_denot _ (sr_get ?a ?r) = sv_denot _ (sr_get ?b ?r2) =>
let v := eval vm_compute in (sr_get a r) in change (sr_get a r) with v;
let v2 := eval vm_compute in (sr_get b r2) in change (sr_get b r2) with v2 end;
first [ reflexivity
| (cbn [sv_denot]; rewrite Z.add_0_r, Z_to_bv_bv_unsigned; rewrite (EEreg 4%nat 4%bv eq_refl), Htp, HTPv; reflexivity) ] |]).
destruct Hr. }
unfold memA. apply (entry_st_ok_full tfibsegs); change (Ereg regs [w64 T; w64 C; w64 D; w64 F; w64 hm]) with E.
- apply regs_ok_Ereg.
- vm_compute. reflexivity.
- assert (RO : Forall (region_ok tfibsegs E (mrestrict H mem)) (map ro_region fsA_rodata)) by (exact (SM0X.rodata_ok_c B TB fsA_rodata ly H mem E (fsA_rodata_chk ly) CONST)).
assert (CK : forall base off (nn : N) e v, sv_denot E e = Z_to_bv 64 v -> 0 <= v < 2 ^ (8 * Z.of_N nn) -> Z.of_N nn <= 8 ->
val_mem tfibsegs (mrestrict H mem) (base + off) (N.to_nat nn) v -> YP09.chunk_ok tfibsegs E (mrestrict H mem) base (YP09.mkChunk off (CVal nn e))).
{ intros. eapply (chunk_ok_val tfibsegs E); eassumption. }
change (stkA :: rTSD :: rTP0 :: rTP8 :: rT :: rC :: rD :: rF :: map ro_region fsA_rodata) with ([stkA; rTSD; rTP0; rTP8; rT; rC; rD; rF] ++ map ro_region fsA_rodata).
apply Forall_app. split; [|exact RO]. repeat apply Forall_cons; try apply Forall_nil.
+ unfold stkA, FS_WIN. apply (region_ok_stack tfibsegs E _ 2 sp0 (- 208)); [exact E2 | lia | lia |].
intros a Ha. apply (YCe5.apresent_writable tfibsegs). apply HpresE. subst sp0. lia.
+ unfold rTSD, aC, region_ok. cbn [YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val]. unfold TSD.
split; [lia|]. split; [lia|]. split; [intros o Ho; exfalso; lia|]. apply Forall_cons; [|apply Forall_nil].
apply (CK 0 _ 8%N _ C); [apply (DEN0 _ C U33); lia | cbn; lia | cbn; lia | rewrite Z.add_0_l; exact VTSD].
+ unfold rTP0, aF, region_ok. cbn [YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val]. unfold TP.
split; [lia|]. split; [lia|]. split; [intros o Ho; exfalso; lia|]. apply Forall_cons; [|apply Forall_nil].
apply (CK 0 _ 8%N _ F); [apply (DEN0 _ F U35); lia | cbn; lia | cbn; lia | rewrite Z.add_0_l; exact VT0].
+ unfold rTP8, aD, region_ok. cbn [YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val]. unfold TP.
split; [lia|]. split; [lia|]. split; [intros o Ho; exfalso; lia|]. apply Forall_cons; [|apply Forall_nil].
apply (CK 0 _ 8%N _ D); [apply (DEN0 _ D U34); lia | cbn; lia | cbn; lia | rewrite Z.add_0_l; exact VT8].
+ unfold rT, aT, region_ok. cbn [YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val]. rewrite U32.
split; [lia|]. split; [lia|]. split; [intros o Ho; exfalso; lia|].
apply Forall_cons; [apply (CK T _ 8%N _ 0x5da128); [reflexivity | cbn; lia | cbn; lia | exact VT48]|].
apply Forall_cons; [apply (CK T _ 8%N _ 0x5da204); [reflexivity | cbn; lia | cbn; lia | exact VT56] | apply Forall_nil].
+ unfold rC, aC, aT, region_ok. cbn [YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val]. rewrite U33.
split; [lia|]. split; [lia|]. split; [intros o Ho; exfalso; lia|]. apply Forall_cons; [|apply Forall_nil].
apply (CK C _ 8%N _ T); [apply (DEN0 _ T U32); lia | cbn; lia | cbn; lia | exact VC152].
+ unfold rD, aD, region_ok. cbn [YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val]. rewrite U34.
split; [lia|]. split; [lia|]. split; [intros o Ho; exfalso; lia|]. apply Forall_cons; [|apply Forall_nil].
apply (CK D _ 8%N _ TP); [reflexivity | cbn; unfold TP; lia | cbn; lia | exact VD24].
+ unfold rF, aF, aH, region_ok. cbn [YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val]. rewrite U35. unfold FS_HOFF.
split; [lia|]. split; [lia|]. split.
{ intros o Ho. apply (YF0x.apresent_writable H mem); [unfold TFIB_IMG_END; lia|].
replace (F + o) with (F + 8 + Z.of_nat (Z.to_nat (o - 8))) by lia.
eapply (YF0x.mbyte_high_apresent H mem); [unfold TFIB_IMG_END; lia|]. apply VFH'. lia. }
apply Forall_cons; [apply (CK F _ 8%N _ hm); [apply (DEN0 _ hm U36); lia | cbn; lia | cbn; lia | exact VFH']|].
apply Forall_cons; [apply (CK F _ 8%N _ 20); [reflexivity | cbn; lia | cbn; lia | exact VF88]|].
apply Forall_cons; [apply (CK F _ 1%N _ 0); [reflexivity | cbn; lia | cbn; lia | exact VF96] | apply Forall_nil].
- apply pairwise_disjoint_of_extents. unfold stkA, rTSD, rTP0, rTP8, rT, rC, rD, rF, aT, aC, aD, aF, aH, fsA_rodata, icpt_rodata, ro_region, extent_of_region, FS_WIN, FS_HOFF, TSD, TP.
cbn [map app fst snd YP09.r_base YP09.r_lo YP09.r_hi base_val Z.of_N]. rewrite E2, U32, U33, U34, U35.
cbn [zpairwise_disjoint zall_disjoint]. unfold zdisj. cbn [fst snd].
repeat split; first [ clear - HT1 HTz; lia | clear - HC1 HCz; lia | clear - HD1 HDz; lia | clear - HF1 HFz; lia
| clear DTF DTC DTD DTS DFC DFD DFS DCD DCS DDS HTz HFz HCz HDz; lia | clear HTz HFz HCz HDz; lia ].
- split; [|split; exact I]. cbn [f_atoms atoms_ok factsA]. unfold afact_ok, aT, aC, aD, aF, aH. cbn [af_lo af_hi af_al2].
rewrite E2, U32, U33, U34, U35, U36. ceil; unfold kHighMemBeg, kHighMemEnd, ASAN_CEIL, kFakeStackSize, FS_WIN.
change (2 ^ 4) with 16. change (2 ^ 12) with 4096. change (2 ^ 3) with 8. change (2 ^ 0) with 1.
repeat split; first [exact Hal16 | exact HTal | exact HCal | exact HDal | exact HFal | apply Z.mod_1_r | clear HTz HFz HCz HDz; lia]. }
clear DTF DTC DTD DTS DFC DFD DCD DCS DDS.
eapply SRr_bind; [apply (fs_phase_to W E FS_LOOP _ _ _ _ _ HS0 r_A)|].
cbv beta. intros Wa ca _ (-> & msA & matA & -> & HSA & HFA & HFrA).
assert (MEQA : forall z : word, ~ (sp0 - 208 <= bv_unsigned z < sp0) -> ~ (F + 8 <= bv_unsigned z < F + 8 + 8) -> ms_mem msA z = mem z).
{ intros z Hz1 Hz2. apply HFA. intros Hin. destruct (memA_windows E _ Hin) as [Hw|Hw]; [rewrite E2 in Hw; unfold FS_WIN in Hw; lia | rewrite U35 in Hw; unfold FS_HOFF in Hw; lia]. }
clear HFA HFrA.
pose proof shapeA_ok as SH. unfold shapeA in SH.
apply andb_prop in SH as [SH R2]. apply andb_prop in SH as [SH R8]. apply andb_prop in SH as [SH R9]. apply andb_prop in SH as [SH R10].
apply andb_prop in SH as [SH R13]. apply andb_prop in SH as [SH R14]. apply andb_prop in SH as [Rpc R12]. apply Z.eqb_eq in Rpc.
assert (RD : forall (r : bv 5) v, reg_is eA (bv_unsigned r) v = true -> getr (ms_regs msA) r = sv_denot E v).
{ intros r v Hr. unfold reg_is, RG in Hr. apply sv_eqb_eq in Hr. rewrite Z_to_bv_bv_unsigned in Hr. rewrite <- Hr. apply (st_ok_reg_denot H E eA msA r HSA). }
pose proof (st_ok_restrict_mkst tfibsegs H E _ _ HSA eq_refl) as HshapeA. rewrite Rpc in HshapeA.
assert (FLAGS : forall p, 0 <= p < FS_N -> rdn tfibsegs (mrestrict H (ms_mem msA)) (Z_to_bv 64 (F + FS_FLOFF + p)) 1 = Some [Z_to_bv 8 (if mem_pos live CID p then 1 else 0)]).
{ intros p Hp. pose proof (FLGS CID p ltac:(unfold CID; lia) ltac:(rewrite HNN; exact Hp)) as Hf.
unfold flag_addr, fs_flag_off in Hf. change (fs_flags_off CID) with (20480 - kFakeFlagsOff) in Hf. unfold kFakeFlagsOff in Hf. fold F in Hf.
apply (proj2 (rdn_mbytes tfibsegs _ 1 _ _)). split; [reflexivity|]. intros i Hi. replace i with 0%nat by lia. cbn [nth_error Z.of_nat]. rewrite Z.add_0_r.
unfold FS_FLOFF. replace (F + 20480 + p) with (F + (4096 + (20480 - 4096) + p)) by lia.
apply (YF0x.aview_byte H). rewrite (aview_same H mem (ms_mem msA)); [exact Hf | apply MEQA; rewrite unsigned_lit_small by lia; unfold sp0 in *; lia]. }
destruct (probe_loop live (F + FS_FLOFF) (mrestrict H (ms_mem msA)) (seg_rom tfibsegs) ltac:(unfold FS_FLOFF, FS_N; lia) FLAGS
(Z.to_nat FS_N) hm (ms_regs msA) pos (hm + (hint' - hint)) Hprobe'
ltac:(rewrite (RD 12%bv _ R12); apply (DEN0 _ hm U36); lia) ltac:(rewrite (RD 14%bv _ R14); reflexivity)
ltac:(rewrite (RD 13%bv _ R13); unfold FS_FLOFF; apply (DEN _ _ F U35); lia) ltac:(rewrite (RD 10%bv _ R10); rewrite Z2Nat.id by (unfold FS_N; lia); reflexivity)
ltac:(rewrite Z2Nat.id by (unfold FS_N; lia); lia) ltac:(lia))
as (regsL & cL & HmsL & L12 & L17 & L15 & L5 & L10 & HcL & LK).
rewrite HshapeA. eapply (SRr_msteps tfibsegs Hwx W); [rewrite restrict_mkst_fx; exact HmsL|].
intros mdL HsbmL _. cbn [ms_mem mkst]. rewrite unrestrict_mkst_mrestrict.
rewrite (same_but_materialized_wvb _ mdL HsbmL), wvb_collapse. clear HsbmL.
set (dlt := hint' - hint) in *. assert (Hdlt : 1 <= dlt) by (subst dlt; lia).
set (FLG := F + FS_FLOFF + pos). set (FF := frame_addr ly CID pos). set (SH := shadow_addr FF).
assert (HFF : FF = F + 1085440 + pos * 128) by (subst FF; rewrite frame_addr_cid; reflexivity).
assert (HB : FS_B = 128) by reflexivity. assert (HFLO : FS_FLOFF = 20480) by reflexivity.
assert (HFLG : FLG = F + 20480 + pos) by (subst FLG; reflexivity).
assert (HFFr : 6275072 <= FF /\ FF + 128 <= F + kFakeStackSize /\ FF mod 64 = 0).
{ rewrite HFF. unfold kFakeStackSize. split; [lia|]. split; [lia|].
replace (F + 1085440 + pos * 128) with ((F / 4096 * 64 + 16960 + pos * 2) * 64); [apply Z_mod_mult|].
pose proof (Z.div_mod F 4096 ltac:(lia)). lia. }
pose proof (Z.div_mod FF 8 ltac:(lia)) as HFF8. pose proof (Z.mod_pos_bound FF 8 ltac:(lia)) as HFF8'.
assert (HF8m : F mod 8 = 0) by (apply Z.mod_divide; [lia|]; exists (F / 4096 * 512); pose proof (Z.div_mod F 4096 ltac:(lia)); lia).
pose proof (Z.div_mod F 8 ltac:(lia)) as HF8. rewrite HF8m, Z.add_0_r in HF8. clear HF8m.
assert (HSH : SH = SHADOW_OFF + FF / 8) by reflexivity. unfold SHADOW_OFF in HSH.
assert (HSHr : RT_asan_stack_malloc_0.SM0Tbl.shLO hi <= SH /\ SH + 16 <= SM1Tbl.shHI hi + 16).
{ rewrite HSH. unfold RT_asan_stack_malloc_0.SM0Tbl.shLO, SM1Tbl.shHI, SM1Tbl.FS_B, kHighShadowBeg, kHighShadowEnd, kLowShadowBeg, kLowShadowEnd, TFIB_IMG_END.
clear - HZ HFF HFFr HFF8 HFF8' Hposr HN. ceil. unfold kFakeStackSize in *. change (128 / 8) with 16. change (6275072 / 8) with 784384. destruct hi; cbn -[Z.div Z.add Z.sub Z.mul]; lia. }
assert (HSHe : 2148213784 <= SH /\ SH + 16 <= 17594333495296).
{ clear - HSHr. unfold RT_asan_stack_malloc_0.SM0Tbl.shLO, SM1Tbl.shHI, SM1Tbl.FS_B, kHighShadowBeg, kHighShadowEnd, kLowShadowBeg, kLowShadowEnd, TFIB_IMG_END in HSHr. change (128 / 8) with 16 in HSHr. change (6275072 / 8) with 784384 in HSHr. destruct hi; cbn -[Z.div Z.add Z.sub Z.mul] in HSHr; lia. }
assert (HSHF : SH + 16 <= F \/ F + 11571200 <= SH).
{ rewrite HSH. clear - HZ HFF HFFr HFF8 HFF8' Hposr HN. unfold kFakeStackSize in *. destruct hi; [left | right]; lia. }
set (EC := Ereg regs [w64 T; w64 C; w64 D; w64 F; w64 hm; Z_to_bv 64 (hm + dlt - 1); w64 pos; w64 FLG; Z_to_bv 64 cL; w64 FF; w64 SH]).
assert (AGR : env_agree 37 E EC).
{ subst E EC. apply (env_agree_Ereg_app regs [w64 T; w64 C; w64 D; w64 F; w64 hm] [Z_to_bv 64 (hm + dlt - 1); w64 pos; w64 FLG; Z_to_bv 64 cL; w64 FF; w64 SH] 37). cbn. lia. }
assert (ECreg : forall i (r : bv 5), Z.of_nat i = bv_unsigned r -> ew EC i = getr regs r) by (intros; subst EC; apply ew_Ereg_nat; assumption).
assert (EC2 : bv_unsigned (ew EC 2) = sp0) by (rewrite (ECreg 2%nat 2%bv eq_refl); reflexivity).
assert (V35 : bv_unsigned (ew EC 35) = F) by (subst EC; rewrite (ew_Ereg_extra regs _ 3); cbn [nth]; apply unsigned_lit_small; lia).
assert (V37 : ew EC 37 = Z_to_bv 64 (hm + dlt - 1)) by (subst EC; exact (ew_Ereg_extra regs _ 5)).
assert (V38 : bv_unsigned (ew EC 38) = pos) by (subst EC; rewrite (ew_Ereg_extra regs _ 6); cbn [nth]; apply unsigned_lit_small; lia).
assert (V39 : bv_unsigned (ew EC 39) = FLG) by (subst EC; rewrite (ew_Ereg_extra regs _ 7); cbn [nth]; apply unsigned_lit_small; unfold kFakeStackSize in *; lia).
assert (V40 : ew EC 40 = Z_to_bv 64 cL) by (subst EC; exact (ew_Ereg_extra regs _ 8)).
assert (V41 : bv_unsigned (ew EC 41) = FF) by (subst EC; rewrite (ew_Ereg_extra regs _ 9); cbn [nth]; apply unsigned_lit_small; unfold kFakeStackSize in *; lia).
assert (V42 : bv_unsigned (ew EC 42) = SH) by (subst EC; rewrite (ew_Ereg_extra regs _ 10); cbn [nth]; apply unsigned_lit_small; lia).
assert (DC0 : forall n z, bv_unsigned (ew EC n) = z -> 0 <= z < 2 ^ 64 -> sv_denot EC (SOff n 0) = Z_to_bv 64 z).
{ intros n z Hn Hr. cbn [sv_denot]. rewrite Hn, Z.add_0_r. reflexivity. }
assert (PRF : forall a, F <= a < F + kFakeStackSize -> apresent H mem a).
{ intros a Ha. pose proof ARF as V.
specialize (V (a - F) ltac:(cbn [snd]; clear - Ha; lia)). cbn [fst aeval] in V. replace (ly_F ly + 0 + (a - F)) with a in V by (subst F; lia).
destruct (mbyte tfibsegs (mrestrict H mem) a) as [b|] eqn:Hb; [| exfalso; apply V; unfold aview; rewrite Hb; reflexivity].
eapply (YF0x.mbyte_high_apresent H mem a); [clear - Ha HF1 HF2; unfold TFIB_IMG_END, kFakeStackSize in *; lia | exact Hb]. }
assert (PRS : forall a, shadow_addr (F + kFakeFramesOff) <= a < shadow_addr (F + kFakeFramesOff) + 1441792 -> apresent H mem a).
{ intros a Ha. pose proof ARFsh as V.
change ((kFakeStackSize - kFakeFramesOff) / 8) with 1441792 in V.
specialize (V (a - shadow_addr (F + kFakeFramesOff)) ltac:(cbn [snd]; clear - Ha; lia)). cbn [fst aeval] in V.
replace (shadow_addr (ly_F ly + kFakeFramesOff) + (a - shadow_addr (F + kFakeFramesOff))) with a in V by (subst F; lia).
destruct (mbyte tfibsegs (mrestrict H mem) a) as [b|] eqn:Hb; [| exfalso; apply V; unfold aview; rewrite Hb; reflexivity].
unfold shadow_addr, kFakeFramesOff, SHADOW_OFF in Ha. replace ((F + (4096 + 32768)) / 8) with (F / 8 + 4608) in Ha by (replace (F + (4096 + 32768)) with ((F / 8 + 4608) * 8) by (clear - HF8; lia); rewrite Z_div_mult by lia; reflexivity).
eapply (YF0x.mbyte_high_apresent H mem a); [clear - Ha HF1 HF2 HF8; unfold TFIB_IMG_END, kFakeStackSize in *; lia | exact Hb]. }
rewrite HshapeA in HSA. rewrite restrict_mkst_fx in HSA.
assert (HSC1 : st_ok tfibsegs EC ssC1 (restrict H (mkst regsL (Z_to_bv 64 FS_FOUND) (ms_mem msA) (seg_rom tfibsegs)))).
{ rewrite restrict_mkst_fx, <- ssC1_eq. unfold preC1. apply st_ok_add_fact; [| reflexivity | unfold aPOS; rewrite V38; unfold FS_N; lia].
apply (st_ok_set_regs_mem tfibsegs 37 E EC eA (ms_regs msA) regsL (Z_to_bv 64 FS_LOOP) FS_FOUND
(mrestrict H (ms_mem msA)) (mrestrict H (ms_mem msA)) memC1 updC1 HSA AGR eA_atoms).
- vm_compute. reflexivity.
- intros r Hr. apply LK. unfold lkeep. repeat split; intros ->; revert Hr; vm_compute; intros Hr; discriminate Hr.
- unfold updC1, aH2, aPOS, aFLG, aCNT. repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; (split; [reflexivity|]).
+ rewrite L12, (DC0 _ ((hm + dlt - 1) mod 2 ^ 64)); [symmetry; apply Z_to_bv64_of_mod | rewrite V37, Z_to_bv_unsigned; reflexivity | apply Z.mod_pos_bound; lia].
+ rewrite L17. symmetry. apply DC0; [exact V38 | lia].
+ rewrite L15. rewrite (DC0 _ FLG V39); [subst FLG; reflexivity | unfold kFakeStackSize in *; lia].
+ rewrite L5. reflexivity.
+ rewrite L10. cbn [sv_denot]. rewrite V40, Z.add_0_r, Z_to_bv_bv_unsigned. reflexivity.
-
pose proof (st_ok_agree tfibsegs 37 E EC eA _ HSA AGR eA_atoms) as HSA'.
pose proof (st_ok_mem_ok tfibsegs EC eA _ HSA') as (WFA & ROKA & PDA).
split; [vm_compute; reflexivity|]. split.
+ unfold memC1. apply Forall_cons; [refine (proj1 (Forall_forall _ _) ROKA (nth 0 (ss_mem eA) stkA) _); apply nth_In; vm_compute; repeat constructor|].
apply Forall_cons.
{ unfold rFLG, aFLG, region_ok. cbn [YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val]. rewrite V39.
assert (Hfb : mbyte tfibsegs (mrestrict H (ms_mem msA)) FLG = Some (Z_to_bv 8 0)).
{ pose proof (FLAGS pos Hposr) as X. rewrite Hfree in X. apply (proj1 (rdn_mbytes tfibsegs _ 1 _ _)) in X as [_ X]. specialize (X 0%nat ltac:(lia)).
cbn [nth_error Z.of_nat] in X. rewrite Z.add_0_r in X. subst FLG. exact X. }
split; [unfold kFakeStackSize in *; lia|]. split; [unfold kFakeStackSize in *; lia|]. split.
{ intros o Ho. replace (FLG + o) with FLG by lia. eapply YF0x.mbyte_high_writable; [unfold TFIB_IMG_END, kFakeStackSize in *; lia | exact Hfb]. }
apply Forall_cons; [|apply Forall_nil]. intros i Hi. cbn [YP09.c_len YP09.cv_len YP09.c_off YP09.c_val Z.of_N] in Hi |- *.
exists (Z_to_bv 8 0). split; [cbn; replace i with 0 by lia; reflexivity | replace (FLG + 0 + i) with FLG by lia; exact Hfb]. }
apply Forall_forall. intros r Hr. apply in_map_iff in Hr as (i & <- & Hi). refine (proj1 (Forall_forall _ _) ROKA _ _). apply nth_In.
assert (Hi15 : (i < 15)%nat) by (clear - Hi; cbn in Hi; lia). eapply Nat.lt_le_trans; [exact Hi15|]. vm_compute. repeat constructor.
+ apply pairwise_disjoint_of_extents. let l' := eval vm_compute in memC1 in change memC1 with l'.
unfold extent_of_region. cbn [map fst snd YP09.r_base YP09.r_lo YP09.r_hi base_val]. rewrite ?EC2, ?V35, ?V39.
cbn [zpairwise_disjoint zall_disjoint]. unfold zdisj. cbn [fst snd].
clear - Hsp44 HF1 HF2 Lbeg Hslo Htop Hposr HN HFLG DFS. unfold kFakeStackSize in *. repeat split; lia. }
eapply SRr_bind; [apply (fs_phase W EC ssC1 _ _ _ _ HSC1 r_C1)|].
cbv beta. intros W1 c1 _ (-> & ms1 & mat1 & -> & HS1 & HFm1 & HFrm1). rewrite ?wvb_wvb in *. cbn [stC1] in HS1.
assert (MEQ1 : forall z : word, ~ (sp0 - 208 <= bv_unsigned z < sp0) -> bv_unsigned z <> FLG -> ~ (F + 8 <= bv_unsigned z < F + 8 + 8) -> ms_mem ms1 z = ms_mem msA z).
{ intros z Hz1 Hz2 Hz3. apply HFm1. intros Hin. destruct (memC1_windows EC _ Hin) as [Hw|[Hw|Hw]]; [rewrite EC2 in Hw; unfold FS_WIN in Hw; lia | rewrite V39 in Hw; lia | rewrite V35 in Hw; unfold FS_HOFF in Hw; lia]. }
clear HFm1 HFrm1.
pose proof C1_facts as (PC1 & R9C1 & AT1 & RV1 & _).
pose proof (st_ok_restrict_mkst tfibsegs H EC _ _ HS1 RV1) as Hshape1. rewrite PC1 in Hshape1. rewrite Hshape1. rewrite Hshape1 in HS1. clear Hshape1.
assert (RD1 : forall (r : bv 5) v, reg_is eC1 (bv_unsigned r) v = true -> getr (ms_regs ms1) r = sv_denot EC v).
{ intros r v Hr. unfold reg_is, RG in Hr. apply sv_eqb_eq in Hr. rewrite Z_to_bv_bv_unsigned in Hr. rewrite <- Hr.
apply (st_ok_reg_denot H EC eC1 (mkst (ms_regs ms1) (Z_to_bv 64 FS_SDFF) (ms_mem ms1) (seg_rom tfibsegs)) r HS1). }
pose proof (RD1 9%bv s1C1 R9C1) as G9. rewrite (s1C1_denot EC F pos V35 V38 ltac:(lia) ltac:(lia) ltac:(unfold FS_FROFF, FS_B, kFakeStackSize in *; lia)) in G9.
unfold FS_FROFF, FS_B in G9. rewrite <- HFF in G9.
rewrite restrict_mkst_fx in HS1.
assert (HSC2 : st_ok tfibsegs EC (ssC2 hi) (restrict H (mkst (ms_regs ms1) (Z_to_bv 64 FS_SDFF) (ms_mem ms1) (seg_rom tfibsegs)))).
{ rewrite restrict_mkst_fx, <- (ssC2_eq hi). unfold preC2. rewrite PC1.
apply st_ok_add_fact; [| reflexivity | unfold aFF; rewrite V41; unfold RT_asan_stack_malloc_0.SM0Tbl.ffLO, SM1Tbl.ffHI, SM1Tbl.FS_B, kHighMemBeg, kLowShadowBeg; clear - HZ HFF Hposr HN CE; unfold kFakeStackSize in *; destruct hi; cbn -[Z.add Z.sub Z.mul]; lia].
apply (st_ok_set_regs_mem tfibsegs 43 EC EC eC1 (ms_regs ms1) (ms_regs ms1) (Z_to_bv 64 FS_SDFF) FS_SDFF (mrestrict H (ms_mem ms1)) (mrestrict H (ms_mem ms1)) memC2 [((9%bv : bv 5), SOff aFF 0)] HS1).
- split; [intros; reflexivity | reflexivity].
- exact AT1.
- vm_compute. reflexivity.
- intros r Hr. reflexivity.
- apply Forall_cons; [|apply Forall_nil]. cbn [fst snd]. split; [reflexivity|]. rewrite G9. symmetry. apply (DC0 _ FF V41). unfold kFakeStackSize in *; lia.
- pose proof (st_ok_mem_ok tfibsegs EC eC1 _ HS1) as (WF1 & ROK1 & PD1).
assert (SPL1 : ss_mem eC1 = nth 0 (ss_mem eC1) stkA :: tl (ss_mem eC1)) by (vm_compute; reflexivity).
rewrite SPL1 in ROK1.
split; [vm_compute; reflexivity|]. split.
+ unfold memC2. apply Forall_cons; [exact (Forall_inv ROK1)|]. apply Forall_cons; [|exact (Forall_inv_tail ROK1)].
unfold rFF, aFF, region_ok. cbn [YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val]. rewrite V41.
split; [lia|]. split; [unfold FS_B; unfold kFakeStackSize in *; lia|]. split; [|apply Forall_nil].
intros o Ho. unfold FS_B in Ho. apply (YF0x.apresent_writable H); [unfold TFIB_IMG_END; unfold kFakeStackSize in *; lia|].
apply (apresent_same H (ms_mem msA)); [apply MEQ1; rewrite unsigned_lit_small by (unfold kFakeStackSize in *; lia); lia |].
apply (apresent_same H mem); [apply MEQA; rewrite unsigned_lit_small by (unfold kFakeStackSize in *; lia); lia|]. apply PRF. lia.
+ apply pairwise_disjoint_of_extents. let l' := eval vm_compute in memC2 in change memC2 with l'.
unfold extent_of_region. cbn [map fst snd YP09.r_base YP09.r_lo YP09.r_hi base_val]. rewrite ?EC2, ?V35, ?V39, ?V41.
cbn [zpairwise_disjoint zall_disjoint]. unfold zdisj. cbn [fst snd].
clear - Hsp44 HF1 HF2 Lbeg Hslo Htop Hposr HN HFLG HFF DFS. unfold kFakeStackSize in *. repeat split; lia. }
eapply SRr_bind; [apply (fs_phase W EC (ssC2 hi) _ _ _ _ HSC2 (r_C2 hi))|].
cbv beta. intros W2 c2 _ (-> & ms2 & mat2 & -> & HS2 & HFm2 & HFrm2). rewrite ?wvb_wvb in *. rewrite (stC2_match hi) in HS2.
assert (MEQ2 : forall z : word, ~ (sp0 - 208 <= bv_unsigned z < sp0) -> ~ (FF <= bv_unsigned z < FF + 128) -> bv_unsigned z <> FLG -> ~ (F + 8 <= bv_unsigned z < F + 8 + 8) ->
ms_mem ms2 z = ms_mem ms1 z).
{ intros z Hz1 Hz2 Hz3 Hz4. apply HFm2. intros Hin. destruct (memC2_windows hi EC _ Hin) as [Hw|[Hw|[Hw|Hw]]];
[rewrite EC2 in Hw; unfold FS_WIN in Hw; lia | rewrite V41 in Hw; unfold FS_B in Hw; lia | rewrite V39 in Hw; lia | rewrite V35 in Hw; unfold FS_HOFF in Hw; lia]. }
clear HFm2 HFrm2.
pose proof (C2_facts hi) as (PC2 & R11C2 & AT2 & RV2 & _).
pose proof (st_ok_restrict_mkst tfibsegs H EC _ _ HS2 RV2) as Hshape2. rewrite PC2 in Hshape2. rewrite Hshape2. rewrite Hshape2 in HS2. clear Hshape2.
assert (RD2 : forall (r : bv 5) v, reg_is (eC2 hi) (bv_unsigned r) v = true -> getr (ms_regs ms2) r = sv_denot EC v).
{ intros r v Hr. unfold reg_is, RG in Hr. apply sv_eqb_eq in Hr. rewrite Z_to_bv_bv_unsigned in Hr. rewrite <- Hr.
apply (st_ok_reg_denot H EC (eC2 hi) (mkst (ms_regs ms2) (Z_to_bv 64 FS_SDSH) (ms_mem ms2) (seg_rom tfibsegs)) r HS2). }
pose proof (RD2 11%bv a1C2 R11C2) as G11. rewrite (a1C2_denot EC FF V41 ltac:(unfold kFakeStackSize in *; lia)) in G11. unfold SHADOW_OFF in G11. rewrite <- HSH in G11.
rewrite restrict_mkst_fx in HS2.
assert (HSC3 : st_ok tfibsegs EC (ssC3 hi) (restrict H (mkst (ms_regs ms2) (Z_to_bv 64 FS_SDSH) (ms_mem ms2) (seg_rom tfibsegs)))).
{ rewrite restrict_mkst_fx, <- (ssC3_eq hi). unfold preC3. rewrite PC2.
apply st_ok_add_fact; [| reflexivity | unfold aSH; rewrite V42; change (FS_B / 8) with 16; clear - HSHr; lia].
apply (st_ok_set_regs_mem tfibsegs 43 EC EC (eC2 hi) (ms_regs ms2) (ms_regs ms2) (Z_to_bv 64 FS_SDSH) FS_SDSH (mrestrict H (ms_mem ms2)) (mrestrict H (ms_mem ms2)) memC3 [((11%bv : bv 5), SOff aSH 0)] HS2).
- split; [intros; reflexivity | reflexivity].
- exact AT2.
- vm_compute. reflexivity.
- intros r Hr. reflexivity.
- apply Forall_cons; [|apply Forall_nil]. cbn [fst snd]. split; [reflexivity|]. rewrite G11. symmetry. apply (DC0 _ SH V42). lia.
- pose proof (st_ok_mem_ok tfibsegs EC (eC2 hi) _ HS2) as (WF2 & ROK2 & PD2).
assert (SPL2 : ss_mem (eC2 hi) = nth 0 memC2e stkA :: tl memC2e) by (rewrite (eC2_mem hi); vm_compute; reflexivity).
rewrite SPL2 in ROK2.
split; [vm_compute; reflexivity|]. split.
+ unfold memC3. apply Forall_cons; [exact (Forall_inv ROK2)|]. apply Forall_cons; [|exact (Forall_inv_tail ROK2)].
unfold rSH, aSH, region_ok. cbn [YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val]. rewrite V42.
change (FS_B / 8) with 16. split; [lia|]. split; [lia|]. split; [|apply Forall_nil].
intros o Ho. apply (YF0x.apresent_writable H); [unfold TFIB_IMG_END; lia|].
apply (apresent_same H (ms_mem ms1)); [apply MEQ2; rewrite unsigned_lit_small by lia; unfold kFakeStackSize, kHighMemBeg in *; lia |].
apply (apresent_same H (ms_mem msA)); [apply MEQ1; rewrite unsigned_lit_small by lia; unfold kFakeStackSize, kHighMemBeg in *; lia |].
apply (apresent_same H mem); [apply MEQA; rewrite unsigned_lit_small by lia; unfold kFakeStackSize, kHighMemBeg in *; lia|].
apply PRS. unfold shadow_addr, kFakeFramesOff, SHADOW_OFF. replace ((F + (4096 + 32768)) / 8) with (F / 8 + 4608) by (replace (F + (4096 + 32768)) with ((F / 8 + 4608) * 8) by (clear - HF8; lia); rewrite Z_div_mult by lia; reflexivity). lia.
+ apply pairwise_disjoint_of_extents. let l' := eval vm_compute in memC3 in change memC3 with l'.
unfold extent_of_region. cbn [map fst snd YP09.r_base YP09.r_lo YP09.r_hi base_val]. rewrite ?EC2, ?V35, ?V39, ?V41, ?V42.
cbn [zpairwise_disjoint zall_disjoint]. unfold zdisj. cbn [fst snd].
clear - Hsp44 HF1 HF2 Lbeg Hslo Htop Hposr HN HFLG HFF HSHe HSHF DFS. unfold kFakeStackSize, kHighMemBeg in *. repeat split; lia. }
eapply SRr_bind; [apply (fs_phase W EC (ssC3 hi) _ _ _ _ HSC3 (r_C3 hi))|].
cbv beta. intros W3 c3 _ (-> & ms3 & mat3 & -> & HS3 & HFm3 & HFrm3). rewrite ?wvb_wvb in *. rewrite (stC3_match hi) in HS3.
assert (MEQ3 : forall z : word, ~ (sp0 - 208 <= bv_unsigned z < sp0) -> ~ (SH <= bv_unsigned z < SH + 16) -> ~ (FF <= bv_unsigned z < FF + 128) ->
bv_unsigned z <> FLG -> ~ (F + 8 <= bv_unsigned z < F + 8 + 8) -> ms_mem ms3 z = ms_mem ms2 z).
{ intros z Hz1 Hz2 Hz3 Hz4 Hz5. apply HFm3. intros Hin. destruct (memC3_windows hi EC _ Hin) as [Hw|[Hw|[Hw|[Hw|Hw]]]];
[rewrite EC2 in Hw; unfold FS_WIN in Hw; lia | rewrite V42 in Hw; change (FS_B / 8) with 16 in Hw; lia | rewrite V41 in Hw; unfold FS_B in Hw; lia
| rewrite V39 in Hw; lia | rewrite V35 in Hw; unfold FS_HOFF in Hw; lia]. }
clear HFm3 HFrm3.
pose proof (C3_facts hi) as (ST3 & RV3 & FB3 & R10C3 & R4C3).
assert (MEQ : forall z : word, ~ (sp0 - 208 <= bv_unsigned z < sp0) -> ~ (SH <= bv_unsigned z < SH + 16) -> ~ (FF <= bv_unsigned z < FF + 128) ->
bv_unsigned z <> FLG -> ~ (F + 8 <= bv_unsigned z < F + 8 + 8) -> ms_mem ms3 z = mem z).
{ intros z Hz1 Hz2 Hz3 Hz4 Hz5. rewrite (MEQ3 z Hz1 Hz2 Hz3 Hz4 Hz5), (MEQ2 z Hz1 Hz3 Hz4 Hz5), (MEQ1 z Hz1 Hz4 Hz5). exact (MEQA z Hz1 Hz5). }
clear MEQ1 MEQ2 MEQ3.
eapply (SRr_ret_at tfibsegs tbl_fs tbl_fs_ok Hwx W EC); [exact HS3 | exact RV3 | rewrite (eC3_pc hi); vm_compute; reflexivity |].
intros mat'. rewrite wvb_wvb.
assert (RD3 : forall (r : bv 5) v, reg_is (eC3 hi) (bv_unsigned r) v = true -> getr (ms_regs ms3) r = sv_denot EC v).
{ intros r v Hr. unfold reg_is, RG in Hr. apply sv_eqb_eq in Hr. rewrite Z_to_bv_bv_unsigned in Hr. rewrite <- Hr. apply (st_ok_reg_denot H EC (eC3 hi) ms3 r HS3). }
assert (RK3 : forall rz, In rz [1; 2; 3; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27] -> getr (ms_regs ms3) (Z_to_bv 5 rz) = getr regs (Z_to_bv 5 rz)).
{ intros rz Hrz. rewrite forallb_forall in FB3. specialize (FB3 rz Hrz). cbn beta in FB3.
assert (Hr32 : 0 <= rz < 32) by (clear - Hrz; cbn in Hrz; lia).
assert (U5 : bv_unsigned (Z_to_bv 5 rz) = rz) by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 5) with 32; apply Z.mod_small; exact Hr32).
rewrite (RD3 (Z_to_bv 5 rz) (SOff (Z.to_nat rz) 0)); [| rewrite U5; exact FB3].
cbn [sv_denot]. rewrite (ECreg (Z.to_nat rz) (Z_to_bv 5 rz)) by (rewrite U5; lia). rewrite Z.add_0_r, Z_to_bv_bv_unsigned. reflexivity. }
pose proof (RK3 1 ltac:(cbn; tauto)) as Q1. replace (Z_to_bv 5 1) with (1%bv : bv 5) in Q1 by (apply bv_eq; reflexivity).
replace (v_jalr (getr (ms_regs ms3) 1) 0) with (w64 (raZ regs)) by (rewrite Q1, Hra; unfold raZ, w64; rewrite Z_to_bv_bv_unsigned; reflexivity).
split; [reflexivity|]. exists (ms_regs ms3), (ms_mem ms3), (with_vm_backing (m_vm_lazy md) mat' md).
pose proof (same_but_materialized_frame md _ (with_vm_backing_same md mat')) as MF.
split; [reflexivity|].
pose proof (st_ok_mem_ok tfibsegs EC (eC3 hi) _ HS3) as (_ & ROK3 & _). change (ms_mem (restrict H ms3)) with (mrestrict H (ms_mem ms3)) in ROK3.
destruct (eC3_regions hi) as (NR0 & NR1 & NR2 & NR3 & NR4).
pose proof (proj1 (Forall_forall _ _) ROK3 _ (nth_error_In _ _ NR1)) as OKSH.
pose proof (proj1 (Forall_forall _ _) ROK3 _ (nth_error_In _ _ NR2)) as OKFF.
pose proof (proj1 (Forall_forall _ _) ROK3 _ (nth_error_In _ _ NR3)) as OKFLG.
pose proof (proj1 (Forall_forall _ _) ROK3 _ (nth_error_In _ _ NR4)) as OKF.
unfold region_ok in OKSH, OKFF, OKFLG, OKF.
destruct rSH3_shape as (BSH & WSH1 & WSH2 & _). destruct rFF3_shape as (BFF & WFF1 & WFF2 & CFF). destruct rFLG3_shape as (BFL & WFL1 & WFL2 & CFL). destruct rF3_shape as (BF & WF1' & WF2' & CF).
rewrite BSH in OKSH. rewrite BFF in OKFF. rewrite BFL in OKFLG. rewrite BF in OKF. cbn [base_val] in OKSH, OKFF, OKFLG, OKF.
unfold aSH in OKSH. unfold aFF in OKFF. unfold aFLG in OKFLG. unfold aF in OKF. rewrite V42 in OKSH. rewrite V41 in OKFF. rewrite V39 in OKFLG. rewrite V35 in OKF.
destruct OKSH as (_ & _ & _ & CHSH). destruct OKFF as (_ & _ & _ & CHFF). destruct OKFLG as (_ & _ & _ & CHFL). destruct OKF as (_ & _ & _ & CHF).
assert (DH : sv_denot EC (SOff aH2 1) = Z_to_bv 64 (hint' mod 2 ^ 64)).
{ cbn [sv_denot]. unfold aH2. rewrite V37. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2 ^ 64).
subst dlt hm. rewrite Zplus_mod_idemp_l. replace (hint mod 2 ^ 64 + (hint' - hint) - 1 + 1) with (hint mod 2 ^ 64 + (hint' - hint)) by lia.
rewrite Zplus_mod_idemp_l, Z.mod_mod by lia. f_equal. lia. }
assert (VMH : val_mem tfibsegs (mrestrict H (ms_mem ms3)) (F + FS_HOFF) 8 (hint' mod 2 ^ 64)).
{ apply (val_of_chunk_ok tfibsegs EC _ F FS_HOFF 8%N (SOff aH2 1) _ (proj1 (Forall_forall _ _) CHF _ (nth_error_In _ _ CF)) DH); [apply Z.mod_pos_bound; cbn; lia | cbn; lia]. }
assert (VMFL : val_mem tfibsegs (mrestrict H (ms_mem ms3)) (FLG + 0) 1 1).
{ apply (val_of_chunk_ok tfibsegs EC _ FLG 0 1%N (SLit 1) 1 (proj1 (Forall_forall _ _) CHFL _ (nth_error_In _ _ CFL)) eq_refl); cbn; lia. }
assert (VMTR : val_mem tfibsegs (mrestrict H (ms_mem ms3)) (FF + (FS_B - 8)) 8 FLG).
{ apply (val_of_chunk_ok tfibsegs EC _ FF (FS_B - 8) 8%N (SOff aFLG 0) FLG (proj1 (Forall_forall _ _) CHFF _ (nth_error_In _ _ CFF))); [apply (DC0 _ FLG V39); unfold kFakeStackSize in *; lia | cbn; unfold kFakeStackSize in *; lia | cbn; lia]. }
assert (ZSH : forall i, 0 <= i < 16 -> aview tfibsegs H (ms_mem ms3) (SH + i) = Some 0).
{ intros i Hi. pose proof (Z.div_mod i 8 ltac:(lia)) as Hd. pose proof (Z.mod_pos_bound i 8 ltac:(lia)) as Hm.
pose proof (rSH3_chunk (i / 8) ltac:(split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia])) as HC.
pose proof (val_of_chunk_ok tfibsegs EC _ SH (8 * (i / 8)) 8%N (SLit 0) 0 (proj1 (Forall_forall _ _) CHSH _ HC) eq_refl ltac:(cbn; lia) ltac:(cbn; lia)) as VM.
pose proof (aview_of_val_mem H (ms_mem ms3) _ 8 0 (Z.to_nat (i mod 8)) VM ltac:(lia)) as X.
rewrite Z2Nat.id in X by lia. replace (SH + 8 * (i / 8) + i mod 8) with (SH + i) in X by lia. rewrite X.
unfold YG0f.le_byte. rewrite Z.mod_0_l, Z.shiftr_0_l by (apply Z.pow_nonzero; lia). reflexivity. }
assert (PW : forall b, (sp0 - 208 <= b < sp0 \/ SH <= b < SH + 16 \/ FF <= b < FF + 128 \/ FLG <= b < FLG + 1 \/ F + 8 <= b < F + 8 + 8) -> apresent H (ms_mem ms3) b).
{ intros b Hb. destruct rSTK3_shape as (BS0 & WS01 & WS02).
destruct Hb as [Hb|[Hb|[Hb|[Hb|Hb]]]].
- apply (st_ok_window_apresent H EC (eC3 hi) ms3 0 rSTK3 b HS3 NR0); [rewrite BS0, WS01, WS02; cbn [base_val]; rewrite EC2; unfold FS_WIN; lia | unfold TFIB_IMG_END; lia].
- apply (st_ok_window_apresent H EC (eC3 hi) ms3 1 rSH3 b HS3 NR1); [rewrite BSH, WSH1, WSH2; cbn [base_val]; unfold aSH; rewrite V42; change (FS_B / 8) with 16; lia | unfold TFIB_IMG_END; lia].
- apply (st_ok_window_apresent H EC (eC3 hi) ms3 2 rFF3 b HS3 NR2); [rewrite BFF, WFF1, WFF2; cbn [base_val]; unfold aFF; rewrite V41; unfold FS_B; lia | unfold TFIB_IMG_END; unfold kFakeStackSize in *; lia].
- apply (st_ok_window_apresent H EC (eC3 hi) ms3 3 rFLG3 b HS3 NR3); [rewrite BFL, WFL1, WFL2; cbn [base_val]; unfold aFLG; rewrite V39; lia | unfold TFIB_IMG_END; unfold kFakeStackSize in *; lia].
- apply (st_ok_window_apresent H EC (eC3 hi) ms3 4 rF3 b HS3 NR4); [rewrite BF, WF1', WF2'; cbn [base_val]; unfold aF; rewrite V35; unfold FS_HOFF; lia | unfold TFIB_IMG_END; unfold kFakeStackSize in *; lia]. }
assert (AVQ : forall a, 0 <= a < 2 ^ 64 -> ~ (sp0 - 208 <= a < sp0 \/ SH <= a < SH + 16 \/ FF <= a < FF + 128 \/ FLG <= a < FLG + 1 \/ F + 8 <= a < F + 8 + 8) ->
aview tfibsegs H (ms_mem ms3) a = aview tfibsegs H mem a).
{ intros a Ha Hn. apply aview_same. apply MEQ; rewrite unsigned_lit_small by exact Ha; clear - Hn; lia. }
assert (NINF : ~ In (CID, pos) (frames S)) by (unfold frames; fold live; apply YG05.mem_pos_false; exact Hfree).
assert (HAR' : ARx ly S' hps W (ms_mem ms3) (with_vm_backing (m_vm_lazy md) mat' md)).
{ rewrite HS'eq. apply (FCI.fi_malloc_law _ _ _ FI ly S hps W mem md (ms_mem ms3) _ CID pos hint' HAR ltac:(unfold CID; lia) Hprobe).
all: change (w_H W) with H.
- intros k Hk. replace (ly_F ly + 8 * CID + Z.of_nat k) with (F + FS_HOFF + Z.of_nat k) by (unfold CID, FS_HOFF; subst F; lia).
rewrite (aview_of_val_mem H (ms_mem ms3) _ 8 _ k VMH Hk). unfold YG0f.le_byte. change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64). rewrite Z.mod_mod by lia. reflexivity.
- rewrite flag_addr_cid. change (ly_F ly + FS_FLOFF + pos) with FLG. pose proof (aview_of_val_mem H (ms_mem ms3) _ 1 _ 0 VMFL ltac:(lia)) as X.
rewrite !Z.add_0_r in X. exact X.
- intros a Ha Hown Nh Nf Nfr Nsh. apply AVQ; [exact Ha|]. intros [Hs|[Hs|[Hs|[Hs|Hs]]]].
+ exact (FCI.fi_stack _ _ _ FI ly S hps W mem md a HAR ltac:(clear - Hs Hslo Htop; lia) Hown).
+ apply Nsh. unfold in_zr. cbn [fst snd]. change (frame_addr ly CID pos) with FF. change (fs_frame_bytes CID / 8) with 16. fold SH. lia.
+ apply Nfr. unfold in_zr. cbn [fst snd]. change (frame_addr ly CID pos) with FF. change (fs_frame_bytes CID) with 128. lia.
+ apply Nf. rewrite flag_addr_cid. change (ly_F ly + FS_FLOFF + pos) with FLG. lia.
+ apply Nh. replace (ly_F ly) with F by reflexivity. unfold CID. lia.
- intros a Hv. rewrite (YE2y.aview_mod _ (ms_mem ms3) a). rewrite (YE2y.aview_mod _ mem a) in Hv.
pose proof (Z.mod_pos_bound a (2 ^ 64) ltac:(lia)) as Hr. set (a' := a mod 2 ^ 64) in *. clearbody a'.
assert (CS : (sp0 - 208 <= a' < sp0 \/ SH <= a' < SH + 16 \/ FF <= a' < FF + 128 \/ FLG <= a' < FLG + 1 \/ F + 8 <= a' < F + 8 + 8) \/
~ (sp0 - 208 <= a' < sp0 \/ SH <= a' < SH + 16 \/ FF <= a' < FF + 128 \/ FLG <= a' < FLG + 1 \/ F + 8 <= a' < F + 8 + 8)) by (clear; lia).
destruct CS as [CS|CS]; [apply aview_some_of_apresent; apply PW; exact CS | rewrite (AVQ a' Hr CS); exact Hv].
- apply MF. - apply MF. - apply MF.
- refine (hs_kept_gen H mem (ms_mem ms3) (fun b => sp0 - 208 <= b < sp0 \/ SH <= b < SH + 16 \/ FF <= b < FF + 128 \/ FLG <= b < FLG + 1 \/ F + 8 <= b < F + 8 + 8) _ _).
+ intros z Hz. apply MEQ; clear - Hz; lia.
+ intros b Hb. exists (ms_mem ms3). exact (PW b Hb). }
split; [exact HAR'|].
split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]].
-
intros r Hr. unfold acallee_saved in Hr.
destruct (Z.eq_dec r 4) as [->|Hr4].
+ replace (Z_to_bv 5 4) with (4%bv : bv 5) by (apply bv_eq; reflexivity). rewrite (RD3 4%bv (SLit TP) R4C3). cbn [sv_denot]. rewrite Htp, HTPv. reflexivity.
+ apply RK3. clear - Hr Hr4. cbn. lia.
- apply with_vm_backing_same.
- rewrite (RD3 10%bv (SOff aFF 0) R10C3). apply (DC0 _ FF V41). unfold kFakeStackSize in *; lia.
- intros i Hi. change (fs_frame_bytes CID / 8) with 16 in Hi. change (shadow_of_addr SHADOW_OFF FF) with SH. exact (ZSH i Hi).
- replace (FF + fs_frame_bytes CID - 8) with (FF + (FS_B - 8)) by (change (fs_frame_bytes CID) with 128; unfold FS_B; lia).
rewrite flag_addr_cid. change (ly_F ly + FS_FLOFF + pos) with FLG. apply (YF0x.val_mem_rdword H (ms_mem ms3) _ FLG); [unfold kFakeStackSize in *; lia | exact VMTR].
- intros a Ha. apply PW. change (fs_frame_bytes CID) with 128 in Ha. lia.
- intros a Ha NS NS' Nstk. apply AVQ; [exact Ha|]. unfold ESTACK in Nstk. intros [Hs|[Hs|[Hs|[Hs|Hs]]]].
+ clear - Hs Nstk. lia.
+ apply NS. apply (FCI.fi_own_free_frame_shadow _ _ _ FI ly S hps W mem md CID pos a HAR ltac:(unfold CID; lia) ltac:(rewrite HNN; exact Hposr) NINF).
change (frame_addr ly CID pos) with FF. change (fs_frame_bytes CID / 8) with 16. fold SH. lia.
+ apply NS. apply (FCI.fi_own_free_frame _ _ _ FI ly S hps W mem md CID pos a HAR ltac:(unfold CID; lia) ltac:(rewrite HNN; exact Hposr) NINF).
change (frame_addr ly CID pos) with FF. change (fs_frame_bytes CID) with 128. lia.
+ apply NS. apply (FCI.fi_own_F_low _ _ _ FI ly S hps W mem md a HAR). fold F. unfold kFakeFramesOff. lia.
+ apply NS. apply (FCI.fi_own_F_low _ _ _ FI ly S hps W mem md a HAR). fold F. unfold kFakeFramesOff. lia.
- intros a Ha. unfold ESTACK in Ha. destruct (Z_lt_le_dec a (sp0 - 208)) as [L|L].
+ apply (apresent_same H mem); [apply MEQ; rewrite unsigned_lit_small by (clear - Ha Hsp44; lia); clear - Ha L Hsp44 HSHe HF1 HF2 HFFr HFF HFLG Hposr HN Lbeg Hslo Htop DFS; unfold kFakeStackSize, kHighMemBeg in *; lia | apply HpresE; clear - Ha L; lia].
+ apply PW. lia.
- intros a _ Hpa. rewrite (YE2y.apresent_mod _ (ms_mem ms3) a). rewrite (YE2y.apresent_mod _ mem a) in Hpa.
pose proof (Z.mod_pos_bound a (2 ^ 64) ltac:(lia)) as Hr. set (a' := a mod 2 ^ 64) in *. clearbody a'.
assert (CS : (sp0 - 208 <= a' < sp0 \/ SH <= a' < SH + 16 \/ FF <= a' < FF + 128 \/ FLG <= a' < FLG + 1 \/ F + 8 <= a' < F + 8 + 8) \/
~ (sp0 - 208 <= a' < sp0 \/ SH <= a' < SH + 16 \/ FF <= a' < FF + 128 \/ FLG <= a' < FLG + 1 \/ F + 8 <= a' < F + 8 + 8)) by (clear; lia).
destruct CS as [CS|CS]; [apply PW; exact CS|].
apply (apresent_same H mem); [apply MEQ; rewrite unsigned_lit_small by exact Hr; clear - CS; lia | exact Hpa].
Qed.
End f.

(* ---- the contract over ARx with the image-presence conjunct: W_frame_x.v:759 astack_malloc_pres_x at class 1 ---- *)
Corollary stack_malloc1_contract_pres_x : forall B
  (ARx : alayout -> astate -> list Z -> world tfibsegs -> (word -> option byte) -> Model -> Prop),
  FCI.fs_iface tfibsegs B ARx -> TfibSyms B -> WFX.astack_malloc_pres_x tfibsegs B ARx 1.
Proof.
intros B ARx FI TB ly S Hp W regs mem md pos S' HPRE Hcnt Hpath. rewrite (ts_code B TB).
exact (tfib_stack_malloc1_at_x B ARx FI TB ly S Hp W regs mem md pos S' HPRE Hcnt Hpath).
Qed.

(* ---- the contract over ARx: FCiface.v:56 astack_malloc_realizes_x at class 1 ---- *)
Corollary stack_malloc1_contract_x : forall B
  (ARx : alayout -> astate -> list Z -> world tfibsegs -> (word -> option byte) -> Model -> Prop),
  FCI.fs_iface tfibsegs B ARx -> TfibSyms B -> FCI.astack_malloc_realizes_x tfibsegs B ARx 1.
Proof.
intros B ARx FI TB.
exact (WFX.astack_malloc_pres_realizes_x tfibsegs B ARx 1 (stack_malloc1_contract_pres_x B ARx FI TB)).
Qed.

(* ---- the instance at cgif's AR (Hp ignored): the statement is AF0s.v:515's stack_malloc1_contract, byte for byte ---- *)
Corollary stack_malloc1_contract_of_x : forall B, AR_laws tfibsegs B -> TfibSyms B -> astack_malloc_realizes tfibsegs B 1.
Proof.
intros B LAWS TB.
exact (FCI.astack_malloc_realizes_of_x tfibsegs B 1
  (stack_malloc1_contract_x B (FCI.AR_nohp tfibsegs B) (FCI.fs_iface_AR tfibsegs B LAWS) TB)).
Qed.

(* ---- the instances at ARcf: fs_iface from AR_laws_cf (FCifaceCf.fs_iface_ARcf) ---- *)
Section cf. Context {ci : CFN.CfImg} {cp : CFN.CfParams}.
Corollary stack_malloc1_contract_cf : forall B,
  DCF.AR_laws_cf tfibsegs B -> TfibSyms B ->
  FCI.astack_malloc_realizes_x tfibsegs B (NCF.ARcf tfibsegs B) 1.
Proof. intros B L TB. exact (stack_malloc1_contract_x B (NCF.ARcf tfibsegs B) (FCC.fs_iface_ARcf tfibsegs B L) TB). Qed.
Corollary stack_malloc1_contract_pres_cf : forall B,
  DCF.AR_laws_cf tfibsegs B -> TfibSyms B ->
  WFX.astack_malloc_pres_x tfibsegs B (NCF.ARcf tfibsegs B) 1.
Proof. intros B L TB. exact (stack_malloc1_contract_pres_x B (NCF.ARcf tfibsegs B) (FCC.fs_iface_ARcf tfibsegs B L) TB). Qed.
End cf.

End d.

Check stack_malloc1_contract_pres_x. Print Assumptions stack_malloc1_contract_pres_x.
Check stack_malloc1_contract_pres_cf. Print Assumptions stack_malloc1_contract_pres_cf.
