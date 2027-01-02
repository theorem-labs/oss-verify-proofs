(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/A/AD1p.v (theorem-labs/oss-verify-proofs@6b32741d849a), with its module paths changed, names TfibSyms -> PcapSyms and its addresses moved to libreac/fuzz_pcap's ASan build. ADAPTED to pcap's program contract (the porter, 2026-10-28: "the program contract is tfib_lib_contract_x_all {rc} (SK : YI16.sink_head) stk G B MT XM_LIB XN_LIB RLO RHI KS, SK EXPLICIT, never inferred"): the donor's LIBC (cgif lib/A/ACfn.v tfib_lib_contract_x, AD1p.v:49) is lib/A/Prog/PcapEntry.v's at the ASan image (SK explicit, G_HARNESS, pcap_KS; RLO / RHI fixed to PcapRelro.v's PCAP_RLO / PCAP_RHI, which lib/A/ACeg.v's in_ro_tfa names, so the donor's RO_IN goes); the output shape is fixed to AgreePcap.ag_out_shape (the one PcapEntry.v states LIBK at; = PcapAsanTop.pcap_shape) instead of the donor's generic {LS}; the sink head is the Section's SK with pcap_head (lib/A/AD1u.v). The proof of tfib_drv_main is the donor's. rule 24: no function proved anew. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the channel-reader premise; the CONFIG_RSEQ auxv layout; the launch's kernel record, exec file name and SIGPIPE disposition; the start-up states computed per CONFIG_RSEQ flag; the launch's channel-reader flag fdchan reads, carried as cs_ok's co_rdr (reac-repacer/fuzz_uci's form); the section lemmas instantiated by a proof-local tactic); internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-11: the carried line above describes libreac/fuzz_pcap's file and names files and declarations of fuzz_pcap that this library lacks, among them lib/A/Prog/PcapEntry.v, the source record pcap_KS, AgreePcap and PcapAsanTop; the addresses of this file's code, which it says were moved to libreac/fuzz_pcap's ASan build, are fuzz_link.asan's: the three formats 0x1d858, 0x1d86d and 0x15903, lib/A/AE3j.v's FMT_open, AE3k.v's FMT_rderr and AE3n.v's FMT_usage; in this file LIBC is lib/A/Prog/LinkEntry.v's tfib_lib_contract_xP at link_amf and LA_NUL, with no source record, and the output shape instance is ZTraceSpec.checksum_shape, the shape that contract states LIBK at; the comments on the two now say so, and the comment on the fully qualified type of SK, which gave fuzz_pcap's AgreePcap as a module this file loads, now says that this library has no AgreePcap. *)
(* Modified by Theorem Labs, 2026-12: 1 comment reworded. *)
(* Modified by Theorem Labs, 2026-12: the library files that moved to the shared proof library are named by their full
   paths there. *)
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool String.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.reac_pw.fuzz_link.images Require Import Asan.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require Import YK11 YK15 YK18 YK0c YK0e YK09 YA0c YA0e YA01 YA02 YA00.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.A Require Import AB12 AB1h AB01r AB1n.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require Import YG0f YG00 YG01 YG0n.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.A Require Import AF0m.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require Import YP0m YP09 YP0l YP08 YP03 YN3q YK04 YA0i YA0n YA0o YA0p.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.A Require Import AB1v.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require Import YD1h.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.A Require Import AD1g AD1f AD2i AD1t.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require Import YG0d.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.A Require Import AD1v AD1w AD2a AD26 AD22 AD1z AD2g AD2c AD2d AD29 AD2e AD1r AD1x AD27 AD1i AD1n.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require Import YG05 YG0q.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require Import YC5d.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.A Require Import ACeg AD1u AD1m AD2k.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib Require ZTraceSpec.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require Import YI16.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.A Require Import AMemFile LinkDrvExit LinkWildRoom.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.A.Prog Require Import PcapRelro LinkEntry LinkEntryA.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.A Require AWH8.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require Import YO05 YO09 YO06 YO01.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require Import YM05.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Import AX2. Import AX2S. Import APG. Import APSG.
Open Scope Z_scope.
Lemma wr_has_nil : forall ch bs T, wr ch bs T [].
Proof. intros. unfold wr. apply t_emit_has_nil. Qed.
Lemma diag_has_nil : forall m fs, diag m fs [].
Proof. intros. unfold diag. apply wr_has_nil. Qed.
Lemma t_alt2_has_nil_l : forall A B, A [] -> t_alt2 A B [].
Proof. intros A B H. left. exact H. Qed.
#[local] Existing Instance YK11.fx0.
(* The output shape link's program contract states LIBK at (lib/A/Prog/LinkEntry.v, LS := ZTraceSpec.checksum_shape). *)
#[local] Existing Instance ZTraceSpec.checksum_shape.
Section b. Context {rc : YM05.RunCeil}.
(* Fully qualified as in libreac/fuzz_pcap's A/AD1p.v, whose AgreePcap loads lib/U's twin of YI16; this library has no
   AgreePcap and no twin of YI16, so here the short qualifier `YI16` would name lib/Reusable/YI16.v alone. *)
Context {SK : OSSVerify.Common.Reusable.YI16.sink_head} {PH : pcap_head}.
Section c.
Variable P : YK11.FPState -> Prop.
Hypothesis P0 : P YK11.fx0.
Variable B : asyms.
Hypothesis HB : PcapSyms B.
Let ARL : AR_laws tfibsegs B := AR_laws_ok tfibsegs B.
Let ML : model_laws (as_universe B) := model_laws_ok (as_universe B) (ts_universe B HB).
Hypothesis AMALLOC : amalloc_realizes tfibsegs B.
Hypothesis AFREE : forall fx : YK11.FPState, P fx -> afree_realizes (fx := fx) tfibsegs B.
Hypothesis AICPY : aintrin_realizes tfibsegs B OCpy (pc_wrap_memcpy (as_code B)).
Hypothesis ARDCHK : aread_check_stmt B.
Variables (MT : ameter_ops) (XM_LIB XN_LIB : Z -> Z).
Hypothesis MT_FREE : forall S m, mo_ok MT S m.
(* donor AD1p.v:49 LIBC, at link's program contract (lib/A/Prog/LinkEntry.v tfib_lib_contract_xP, SK explicit; RLO / RHI are
   PCAP_RLO / PCAP_RHI, which in_ro_tfa already names, so the donor's RO_IN is not needed). *)
Hypothesis LIBC : forall fx : YK11.FPState, P fx ->
tfib_lib_contract_xP (fx := fx) SK tfibsegs PCAP_RLO PCAP_RHI A_LLVMF RA_LLVMF A_EMPTY LLVMF_STK G_HARNESS B MT XM_LIB XN_LIB link_amf LA_NUL P.
Let MSITE : malloc_site_tfa B := tfib_malloc_site B HB ML AMALLOC.
Let RCHK : read_check_tfa B := tfib_read_check B ARDCHK.
Let MCPY : memcpy_site_tfa B := tfib_memcpy_site B AICPY.
Let FREE : free_site_tfa B := tfib_free_site B HB ML (AFREE YK11.fx0 P0).
Let FREEN : free_null_site_tfa B := tfib_free_null_site B HB ML (AFREE YK11.fx0 P0).
Variable xst : nat -> (word -> bool) -> (word -> option byte) -> Prop.
Hypothesis XFR : xst_frame_tfa xst.
Hypothesis PF1 : forall fx : YK11.FPState, P fx -> printf_first_tfa (fx := fx) B xst.
Hypothesis PFN : forall fx : YK11.FPState, P fx -> printf_next_tfa (fx := fx) B xst.
Variable est : (word -> bool) -> (word -> option byte) -> Prop.
Hypothesis ESTI : est_img_tfa est.
Hypothesis ESTF : est_frame_tfa est.
Hypothesis FWS : fwrite_site_tfa B est.
Hypothesis RFS : refused_site_tfa B est.
Hypothesis FPO : fprintf_s_site_tfa B est 0x1d858 (strB "cli: cannot open "%string) nlB.
Hypothesis FPR : fprintf_s_site_tfa B est 0x1d86d (strB "cli: read error on "%string) nlB.
Hypothesis FPU : fprintf_s_site_tfa B est 0x15903 (strB "usage: "%string) (strB " INPUT"%string ++ nlB).
Hypothesis EXS : forall fx : YK11.FPState, P fx -> exit_site_tfa (fx := fx) B est xst.
Hypothesis EXITF : forall fx : YK11.FPState, P fx -> exit_file_tfa (fx := fx) B xst.
Hypothesis WROOM : (LINK_CALLS_MAX * LINK_WILD_PER_CALL <= u_wmax (as_universe B))%nat.
Let EXS0 : exit_site_tfa B est xst := EXS YK11.fx0 P0.
Let RDERR : rderr_leaf_tfa B := tfib_rderr_leaf B HB ARL xst est XFR ESTF FPR EXS0.
Let REFUSED : refused_leaf_tfa B := tfib_refused_leaf B HB ARL xst est XFR ESTF RFS EXS0.
Let SHORT : short_leaf_tfa B := tfib_short_leaf B HB ARL ML xst est XFR ESTF FWS EXS0 FREE.
Let OVERRUN : overrun_leaf_tfa B := tfib_overrun_leaf B HB ARL ML xst est XFR ESTF FWS EXS0 FREE.
Let EXITL : exit_leaf_tfa B xst := tfib_exit_leafT B xst (tfib_exit_leaf B HB ARL xst est XFR ESTI ESTF EXS0) (EXITF YK11.fx0 P0).
Let HCO : cannot_open_tfa B := tfib_cannot_open B HB ARL xst est XFR ESTF FPO EXS0.
Let LOOPL : loop_L_x B xst := tfib_loop_L B HB ARL ML xst P
(fun fx H => tfib_lib_site_x (fx := fx) B ARL MT XM_LIB XN_LIB MT_FREE P (LIBC fx H)) PF1 PFN
(fun fx H => tfib_free_site (fx := fx) B HB ML (AFREE fx H)) (fun fx H => tfib_free_null_site (fx := fx) B HB ML (AFREE fx H))
(fun fx H => tfib_exit_leafT (fx := fx) B xst (tfib_exit_leaf (fx := fx) B HB ARL xst est XFR ESTI ESTF (EXS fx H)) (EXITF fx H))
XFR YK11.fx0 P0.
Let RUNQM : run_QM_tfa B := tfib_run_QM B HB ARL ML MSITE MCPY FREE xst EXITL XFR LOOPL WROOM.
Let RUNQ : run_Q_tfa B := tfib_run_Q B HB ARL xst LOOPL RUNQM WROOM.
Let POSTP : post_P_tfa B := tfib_post_P B HB ARL RUNQ.
Let HDR : hdr_tfa B := tfib_hdr B HB ARL SHORT OVERRUN POSTP.
Let RDD : rd0_dir_tfa B := tfib_rd0_dir B HB ARL RDERR.
Let RDF : rd0_file_tfa B := tfib_rd0_file B HB ARL ML MSITE RCHK MCPY FREE REFUSED HDR.
Let HFILE : file_arm_tfa B := tfib_file_arm B HB ARL ML MSITE RDF.
Let HDIR : dir_arm_tfa B := tfib_dir_arm B HB ARL ML MSITE RDD.
(* LPS 727298f3: the driver's main over the hand-off state of the run's own CONFIG_RSEQ flag
   ([AB01r.HS_tfib_r]), with the stack invariant abstract and the launch's [entry_launch_ok_va],
   the statement [AD1q.drv_mainX_stmt] reads (as libreac/fuzz_boxreg's A/AD1q.v).  The section
   lemmas of AD1g/AD1f/AD2i/AD2k are taken at this lemma's arguments, whatever subset each one
   abstracts (the proof-local [inst]), as A/AD1d.v does. *)
Theorem tfib_drv_main : forall (sp : word) (rdraw : EntryDraw) (brk mbase : word) (inp : ProcInput) (h : nat) (ch : acs) (E : env) (R : bvmap 5 word)
(FULL : word -> option byte) (model : Model) (SINV : env -> (word -> option byte) -> Prop),
valid_sp sp -> valid_brk TSEGS brk -> entry_stack_fits sp (in_argv inp) (in_envp inp) -> valid_input inp ->
entry_launch_ok_va Sv48 (mkEntry sp brk mbase rdraw) inp ->
YM05.ceil_of_top (bv_unsigned sp - stack_max_size) ->
HS_tfib_r (rseq_z (kb_rseq (in_kernel inp))) h = Some ch ->
(forall E' M, SINV E' M -> uE E' e_sp0 = YA02.TOP sp + 8388608) ->
cs_ok TSEGS TFIB YA02.LIMIT (YA02.TOP sp) SINV
(YA02.argH0 sp rdraw (in_argv inp) (in_envp inp) (in_image_fs inp) (in_stdin inp) (in_uid inp) (in_gid inp) (in_hwcap inp)
  (in_groups inp) (in_net inp) (in_nofile inp) (in_sigmask inp) (in_urandom inp) (in_tmp inp) (in_kernel inp)
  (in_execfn inp) (in_sigpipe_default inp)) (in_fs inp) E ch R FULL model ->
(forall n, (n < NX0G)%nat -> ev E n = ev (YA02.E0 sp rdraw brk (in_argv inp) (in_envp inp) (in_image_fs inp) (in_stdin inp)
  (in_uid inp) (in_gid inp) (in_hwcap inp) (in_groups inp) (in_net inp) (in_nofile inp) (in_sigmask inp) (in_urandom inp)
  (in_tmp inp) (in_kernel inp) (in_execfn inp) (in_sigpipe_default inp)) n) ->
(forall a, YA02.argH0 sp rdraw (in_argv inp) (in_envp inp) (in_image_fs inp) (in_stdin inp) (in_uid inp) (in_gid inp) (in_hwcap inp)
  (in_groups inp) (in_net inp) (in_nofile inp) (in_sigmask inp) (in_urandom inp) (in_tmp inp) (in_kernel inp)
  (in_execfn inp) (in_sigpipe_default inp) E a = true ->
FULL a = wrap_mem inp mbase TPH (Z_to_bv 64 (Z.of_N Asan.M.init_pc)) sp rdraw a) ->
srealizes TSEGS (cfg_of TSEGS R (pc ch) FULL model) (CLOSEDX inp).
Proof.
intros sp rdraw brk mbase inp h ch E R FULL model SINV Hsp Hbrk Hfit Hvi Hlau Hceil Hch SINV_sp0 HC HE HM.
pose proof Hvi as (Hva & Hve & Hvfs & _).
assert (Hvl : valid_launch inp) by (unfold valid_input in Hvi; tauto).
pose proof AD1g.sliver_allowed as SLA.
(* this unit's AD2i world W1 takes the shadow-band word fact H1_8 (A/AWH8.v), as before the port. *)
pose proof AWH8.H1_H8 as H8.
pose proof AD2i.tfib_main_entry as ME.
pose proof tfib_AR as HAR.
pose proof tfib_top_ok as HTOP.
pose proof tfib_finv_handoff as HFI.
(* The section lemmas at this proof's names, whatever subset of their section arguments each one abstracts.
   The tactic is local to this proof: a top-level [Ltac] resolves each name it uses where it is defined,
   and these names exist only after the [intros] above (as in libreac/fuzz_pcap's copy). *)
let inst H := (try specialize (H B); try specialize (H HB); try specialize (H sp); try specialize (H rdraw); try specialize (H brk); try specialize (H mbase); try specialize (H inp); try specialize (H Hsp); try specialize (H Hva); try specialize (H Hve); try specialize (H Hfit); try specialize (H Hvl); try specialize (H Hlau); try specialize (H Hvi); try specialize (H h); try specialize (H ch); try specialize (H E); try specialize (H R); try specialize (H FULL); try specialize (H model); try specialize (H Hch); try specialize (H SINV); try specialize (H SINV_sp0); try specialize (H HC); try specialize (H HE); try specialize (H HM); try specialize (H SLA); try specialize (H H8); try specialize (H rc); try specialize (H Hceil)) in
(inst SLA; inst H8; inst ME; inst HAR; inst HTOP; inst HFI).
destruct ME as (Hpc & HST & HAI & Hfs & Hfds & _).
(* LPS 727298f3: [fdchan]'s third conjunct.  [cs_ok]'s last field [co_rdr] (YA0e.v:253)
   carries the launch's channel-reader flag, which [YA02.init_cs_ok] proves by
   computation; [eapply] leaves the projection's other arguments to [HC]. *)
assert (Hcr : m_channel_reader model = true) by (eapply co_rdr; exact HC).
rewrite Hpc. change (cfg_of TSEGS R TFIB_MAIN FULL model) with (mkCfg (mkst R (Z_to_bv 64 TFIB_MAIN) FULL (seg_rom tfibsegs)) model).
change TSEGS with tfibsegs in HST, HAI, HAR |- *. unfold CLOSEDX.
destruct (Nat.eq_dec (length (in_argv inp)) 2) as [Hlen|Hlen].
- assert (Hargv : exists a0 p, in_argv inp = [a0; p]).
{ clear -Hlen. destruct (in_argv inp) as [|a0 [|p [|x r]]]; try (cbn in Hlen; lia). exists a0, p. reflexivity. }
destruct Hargv as (a0 & p & Hargv).
destruct (HST true ltac:(unfold two_ok; rewrite Hargv; cbn; lia)) as [HS HR].
replace (CLOSEDX_args (in_argv inp) (in_fs inp)) with (CLOSEDX_args [a0; p] (in_fs inp)) by (rewrite Hargv; reflexivity).
eapply (tfib_arm_argv2 B HB ARL HCO HFILE HDIR sp brk mbase inp rdraw); eassumption.
- destruct (HST false I) as [HS HR].
replace (CLOSEDX_args (in_argv inp) (in_fs inp)) with (diag (msg_usage (nth 0 (in_argv inp) [])) (in_fs inp)).
2:{ clear -Hlen. unfold CLOSEDX_args. destruct (in_argv inp) as [|x [|y [|z r]]]; try reflexivity. cbn in Hlen. lia. }
eapply (tfib_usage B HB ARL xst est XFR ESTF FPU EXS0 sp brk mbase inp rdraw); eassumption.
Qed.
End c.
End b.
