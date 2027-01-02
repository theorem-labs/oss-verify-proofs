(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code (the sentence is split, its names in the same order); lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables
   on 22 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: its redefinition of zify_convert_to_euclidean_division_equations_flag made
   Local; 1 Local redefinition of a tactic from Stdlib's Zify, so its proofs run the same tactic body as before. *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code (the sentence is split, its names in the same order); lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables
   on 15 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: its redefinition of
   zify_convert_to_euclidean_division_equations_flag made Local. *)
(* Modified by Theorem Labs, 2026-12: 2 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; comments that gave a merged file's path give its new place; lines that got too long are broken; 4
   comments are reworded in the modules AsanNodesStartX (2), AsanNodesStartXInit (2); 1 comment is removed in the module
   AsanNodesStartXInit; a new comment says what the modules hold; the proofs are the sources' own; the sources, in the
   order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanNodesStartX.v,
   sha256 7798fce176b58c1ce41c0bcb397dae630e733dca11eff4a6b23cb6c714bee41a;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanNodesStartXInit.v,
   sha256 e8df77dc25926dd5c4986331b64540954bf6fa58f5c1391ecf0f82c6d94e2c99. *)
(* 2 modules, each named after the file that it was; other files name them AsanStartupSteps.<module>. What they hold:
   - that three steps of the start-up plan (the scans of the environment and of the program's name, and the layout of
     the arguments) are sound: AsanNodesStartX, AsanNodesStartXInit. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Logic.FunctionalExtensionality.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.StackLayout LinuxProcessSem.Fs LinuxProcessSem.State LinuxProcessSem.Monad LinuxProcessSem.Specs
  LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require PropExec.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require
  AsanTraceLemmasAndSymbolicSteps_CatExec AsanTraceLemmas_Writes StoreOk AsanTraceLemmasAndSymbolicSteps_DrainSim
  ShapeAlg AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame AgentLib Hoare AsanTraceLemmas_EntryStackAndArgvEnv
  AsanAcct AsanSymbolicStepsAndStartupPlan AxSymExec3 AxSymExec3Sound AsanPlan AsanStartupPlanAndTraceLemmas
  AsanNodesAux AsanStartLoops AsanPlanCore AsanInit AsanCeil.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.

Module AsanNodesStartX.
(* AsanNodesStartX: this library's text, with the edits that linux-process-semantics made to
   theories/Common/AsanNodesStartX.v *)

Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import Stdlib.Logic.FunctionalExtensionality.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.PropExec.
Import AsanTraceLemmasAndSymbolicSteps_CatExec.CatExec AsanTraceLemmas_Writes.CatSim
  AsanTraceLemmasAndSymbolicSteps_CatExec.SeqExec
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.StoreOk
  AsanTraceLemmasAndSymbolicSteps_DrainSim.StepTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.ShapeAlg
  AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame.SpinAlg
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.AgentLib
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.Hoare
  AsanTraceLemmas_EntryStackAndArgvEnv.RefLayout AsanAcct AsanSymbolicStepsAndStartupPlan.AsanAcctShape.
Import AxSymExec3 AxSymExec3Sound AsanSymbolicStepsAndStartupPlan.AxSymRun3 AsanPlan
  AsanStartupPlanAndTraceLemmas.AsanPlanSound.
Import AsanNodesAux AsanStartLoops AsanPlanCore.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.false).
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Section NodesD.
  Variable SEGS : list Segment.
  (* SEGS is the checker's list; the run reads SEGS ++ VSEGS *)
  Variable VSEGS : list Segment.
  Hypothesis VSEGS_nx : Forall (fun s => seg_executable s = false) VSEGS.
  Variable A : atable.
  Variable nx0 : nat.
  Variable LIMIT : Z.
  Variable rz : Z.
  Variable SINV : env -> (word -> option byte) -> Prop.
  Variable argH : env -> word -> bool.
  Variable FS0 : Fs.Fs.
  Hypothesis SEGS_wx : wx_segs_nowrap SEGS.
  Hypothesis SEGS_in_hull : forall a : word, in_hull A (bv_unsigned a) = false -> find_segment SEGS (bv_unsigned a) 1 = None.
  Hypothesis HULL_ok : hull_ok A.
  Hypothesis argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
  Hypothesis argH_agree : forall E E' (a : word), env_agree nx0 E E' -> argH E a = argH E' a.
  Hypothesis SINV_frame : forall E M M', (forall a, argH E a = true -> M' a = M a) -> SINV E M -> SINV E M'.
  Hypothesis SINV_agree : forall E E' M, env_agree nx0 E E' -> SINV E M -> SINV E' M.

  #[local] Notation Hv := (AsanNodesAux.Hv A).
  #[local] Notation lazy_cover_vis := (AsanNodesAux.lazy_cover_vis SEGS A LIMIT SINV argH FS0 HULL_ok).
  #[local] Notation H_off_segments_vis := (AsanNodesAux.H_off_segments_vis SEGS A SEGS_in_hull).
  #[local] Notation mrestrict_Hv_high := (AsanNodesAux.mrestrict_Hv_high A).
  #[local] Notation Mr_grows_Hv := (AsanNodesAux.Mr_grows_Hv A argH).

  Variables we1 we2 we3 wp0 wp1 wp2 wp3 wp4 : bv 32.
  Hypothesis Xenv : 0 <= x_envscan A /\ x_envscan A + 12 < 2 ^ 64 /\ x_envscan_k A = x_envscan A + 12.
  Hypothesis Fe1 : fetch_word SEGS (Z_to_bv 64 (x_envscan A)) = Some we1.
  Hypothesis Fe2 : fetch_word SEGS (Z_to_bv 64 (x_envscan A + 4)) = Some we2.
  Hypothesis Fe3 : fetch_word SEGS (Z_to_bv 64 (x_envscan A + 8)) = Some we3.
  Hypothesis Ee : is_ecall we1 = false /\ is_ecall we2 = false /\ is_ecall we3 = false.
  Hypothesis De1 : decode_any we1 = Some (Load SZ8 true 10 9 0, 4%Z).
  Hypothesis De2 : decode_any we2 = Some (OpImm ALU_ADD 9 9 8, 4%Z).
  Hypothesis De3 : decode_any we3 = Some (Branch BC_NE 10 0 8184, 4%Z).
  Hypothesis Xpn : 8 <= x_pnscan A /\ x_pnscan A + 12 < 2 ^ 64 /\ x_pnscan_k A = x_pnscan A + 12.
  Hypothesis Fp0 : fetch_word SEGS (Z_to_bv 64 (x_pnscan A - 8)) = Some wp0.
  Hypothesis Fp1 : fetch_word SEGS (Z_to_bv 64 (x_pnscan A - 4)) = Some wp1.
  Hypothesis Fp2 : fetch_word SEGS (Z_to_bv 64 (x_pnscan A)) = Some wp2.
  Hypothesis Fp3 : fetch_word SEGS (Z_to_bv 64 (x_pnscan A + 4)) = Some wp3.
  Hypothesis Fp4 : fetch_word SEGS (Z_to_bv 64 (x_pnscan A + 8)) = Some wp4.
  Hypothesis Ep : is_ecall wp0 = false /\ is_ecall wp1 = false /\ is_ecall wp2 = false /\ is_ecall wp3 = false /\ is_ecall wp4 = false.
  Hypothesis Dp0 : decode_any wp0 = Some (Store SZ8 10 11 0, 4%Z).
  Hypothesis Dp1 : decode_any wp1 = Some (OpImm ALU_ADD 11 11 1, 4%Z).
  Hypothesis Dp2 : decode_any wp2 = Some (Load SZ1 false 13 11 4095, 4%Z).
  Hypothesis Dp3 : decode_any wp3 = Some (Branch BC_EQ 13 12 8180, 4%Z).
  Hypothesis Dp4 : decode_any wp4 = Some (Branch BC_NE 13 0 8180, 4%Z).

  Variable ph : PhdrInfo.
  Variable inp : ProcInput.
  Variable mbase : word.
  Variable entry : word.
  Variable sp : word.
  Variable brk : word.
  Variable rdraw : EntryDraw.
  Hypothesis Hva : valid_argv (in_argv inp).
  Hypothesis Hve : valid_envp (in_envp inp).
  Hypothesis Hvl : valid_launch inp.
  Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp brk mbase rdraw) inp.
  Hypothesis Hsp_lo : sp_window_lo <= bv_unsigned sp.
  Hypothesis Hsp_hi : bv_unsigned sp <= sp_window_hi.

  Let argv := in_argv inp.
  Let envp := in_envp inp.
  Let execfn := in_execfn inp.
  Let rseq := kb_rseq (in_kernel inp).
  Let top := ed_top rdraw.
  Let usp := bv_unsigned sp.
  Let argc := Z.of_nat (length argv).
  Let envc := Z.of_nat (length envp).
  Let s0 := nth 0 argv [].
  Let bsb := entry_stack_image inp mbase ph entry sp rdraw.
  Let EA := usp + 8 * argc + 16.
  Let STR0 := usp + Z.of_nat (cat_string_off rseq sp top argv envp execfn).

  Hypothesis SINV_vals : forall E M, SINV E M ->
    uE E e_envp = EA /\ ev E V_ENVC = Z_to_bv 64 envc /\ uE E (e_str0 rz) = STR0.
  (* the stack window: the plan's e_sp0 is the entry sp *)
  Hypothesis SINV_sp0 : forall E M, SINV E M -> uE E e_sp0 = usp.
  Hypothesis SINV_envp : forall E M (a : word), SINV E M ->
    EA <= bv_unsigned a < EA + 8 * envc + 8 -> M a = wrap_mem inp mbase ph entry sp rdraw a.
  Hypothesis SINV_str0 : forall E M (a : word), SINV E M ->
    STR0 <= bv_unsigned a <= STR0 + Z.of_nat (length s0) -> M a = wrap_mem inp mbase ph entry sp rdraw a.


  Lemma len_av : 1 <= argc <= 1024.
  Proof using inp sp rdraw Hva. ltac2:(PinC.pin_clear [@inp; @sp; @rdraw; @Hva; @argc; @argv]). unfold argc, argv.
    destruct Hva as [H _]. lia. Qed.
  Lemma len_ev : 0 <= envc <= 256.
  Proof using inp sp rdraw Hve. ltac2:(PinC.pin_clear [@inp; @sp; @rdraw; @Hve; @envc; @envp]). unfold envc, envp.
    destruct Hve as [H _]. lia. Qed.
  Lemma len_s0 : Z.of_nat (length s0) <= 131071.
  Proof using inp sp rdraw Hva. ltac2:(PinC.pin_clear [@inp; @sp; @rdraw; @Hva; @s0; @argv]). unfold s0, argv. apply
    (valid_argv_str_len (in_argv inp) 0 Hva). destruct Hva as [H _]. lia. Qed.
  Lemma usp_lo : 0x7fff80000000 <= usp.
  Proof using inp sp rdraw Hsp_lo. ltac2:(PinC.pin_clear [@inp; @sp; @rdraw; @Hsp_lo; @usp]). unfold usp. unfold
    sp_window_lo in Hsp_lo. lia. Qed.
  Lemma usp_hi : usp <= 0x800000000000.
  Proof using inp sp rdraw Hsp_hi. ltac2:(PinC.pin_clear [@inp; @sp; @rdraw; @Hsp_hi; @usp]). unfold usp. unfold
    sp_window_hi in Hsp_hi. lia. Qed.
  Lemma bsb_nw : usp + Z.of_nat (length bsb) < 2 ^ 64.
  Proof using ph inp mbase entry sp brk rdraw Hlau. ltac2:(PinC.pin_clear [@ph; @inp; @mbase; @entry; @sp; @brk; @rdraw;
    @Hlau; @usp; @bsb]).
    unfold usp, bsb.
    exact (entry_stack_image_no_wrap Sv48 inp mbase ph entry sp brk rdraw Hlau).
  Qed.

  Lemma length_bsb_sum : Z.of_nat (length bsb)
    = Z.of_nat (cat_string_off rseq sp top argv envp execfn)
      + Z.of_nat (launch_string_bytes argv envp execfn) + 8.
  Proof using ph inp mbase entry sp rdraw. ltac2:(PinC.pin_clear [@ph; @inp; @mbase; @entry; @sp; @rdraw; @bsb; @rseq;
    @argv; @envp; @execfn; @top]).
    unfold bsb. rewrite entry_stack_image_block, length_build_stack_bytes.
    unfold cat_string_off, rseq, argv, envp, execfn, top.
    change (la_rseq (launch_auxv inp sp mbase)) with (kb_rseq (in_kernel inp)). lia.
  Qed.

  Lemma s0_le_strings :
    Z.of_nat (length s0) + 1 <= Z.of_nat (launch_string_bytes argv envp execfn).
  Proof using rz SINV ph inp mbase entry sp rdraw Hva SINV_vals SINV_envp SINV_str0. ltac2:(PinC.pin_clear [@rz; @SINV;
    @ph; @inp; @mbase; @entry; @sp; @rdraw; @Hva; @SINV_vals; @SINV_envp; @SINV_str0; @s0; @argv; @envp; @a]).
    unfold launch_string_bytes, s0, argv, envp.
    pose proof (Nat2Z.is_nonneg (length (flatten_strings (in_envp inp)))).
    pose proof (Nat2Z.is_nonneg (length (in_execfn inp))).
    destruct (in_argv inp) as [|a t] eqn:Ea.
    - destruct Hva as [[Hc _] _]. cbn in Hc. lia.
    - cbn [flatten_strings flat_map nth]. rewrite !length_app. cbn [length]. lia.
  Qed.

  Lemma str0_hi : STR0 + Z.of_nat (length s0) + 9 <= usp + Z.of_nat (length bsb).
  Proof using rz SINV ph inp mbase entry sp rdraw Hva SINV_vals SINV_envp SINV_str0. ltac2:(PinC.pin_clear [@rz; @SINV;
    @ph; @inp; @mbase; @entry; @sp; @rdraw; @Hva; @SINV_vals; @SINV_envp; @SINV_str0; @STR0; @usp]).
    pose proof s0_le_strings. pose proof length_bsb_sum. unfold STR0, usp in *. lia.
  Qed.

  Lemma str0_ge : usp <= STR0.
  Proof using inp sp rdraw. ltac2:(PinC.pin_clear [@inp; @sp; @rdraw; @STR0; @usp]). unfold STR0, usp. lia. Qed.

  Lemma str0_nw : STR0 + Z.of_nat (length s0) + 2 < 2 ^ 64.
  Proof using rz SINV ph inp mbase entry sp brk rdraw Hva Hlau SINV_vals SINV_envp SINV_str0. ltac2:(PinC.pin_clear
    [@rz; @SINV; @ph; @inp; @mbase; @entry; @sp; @brk; @rdraw; @Hva; @Hlau; @SINV_vals; @SINV_envp; @SINV_str0]). pose
    proof str0_hi. pose proof bsb_nw. lia. Qed.

  Lemma STR0_eq : cat_argv_ptr (ed_top rdraw) (in_argv inp) (in_envp inp) (in_execfn inp) 0 = Z_to_bv 64 STR0.
  Proof using ph inp mbase entry sp brk rdraw Hva Hve Hlau Hsp_lo Hsp_hi. ltac2:(PinC.pin_clear [@ph; @inp; @mbase;
    @entry; @sp; @brk; @rdraw; @Hva; @Hve; @Hlau; @Hsp_lo; @Hsp_hi; @STR0; @usp; @rseq; @argv; @envp; @execfn; @top]).
    pose proof len_av. pose proof len_ev. pose proof usp_hi. pose proof usp_lo. pose proof bsb_nw.
    unfold STR0, usp, rseq, argv, envp, execfn, top in *.
    rewrite (cat_argv_ptr_offset (ed_top rdraw) (in_argv inp) (in_envp inp) (in_execfn inp) 0)
      by (destruct Hva as [Hl _]; lia).
    change (total_arg_bytes_nat (firstn 0 (in_argv inp))) with 0%nat.
    rewrite (cat_string_base_offset Sv48 inp mbase sp brk rdraw Hlau).
    rewrite nat_to_word_add_merge, word_add_nat. f_equal. lia.
  Qed.

  Lemma rd_envp_k : forall M k, (k < length envp)%nat ->
    (forall a : word, EA <= bv_unsigned a < EA + 8 * envc + 8 -> M a = wrap_mem inp mbase ph entry sp rdraw a) ->
    rdn SEGS M (Z_to_bv 64 (EA + 8 * Z.of_nat k)) 8 = Some (word_to_le_bytes 8 (cat_envp_ptr top argv envp execfn k)).
  Proof using SEGS ph inp mbase entry sp brk rdraw Hva Hve Hvl Hlau Hsp_lo Hsp_hi. ltac2:(PinC.pin_clear [@SEGS; @ph;
    @inp; @mbase; @entry; @sp; @brk; @rdraw; @Hva; @Hve; @Hvl; @Hlau; @Hsp_lo; @Hsp_hi; @envc; @EA; @argv; @envp;
    @execfn; @top; @argc; @usp; @a]).
    intros M k Hk HM. pose proof len_av. pose proof len_ev. pose proof usp_lo. pose proof usp_hi.
    assert (Hk' : Z.of_nat k < envc) by (unfold envc; lia).
    rewrite (rdn_ext SEGS 8 M (wrap_mem inp mbase ph entry sp rdraw)).
    - rewrite rdn_wrap_stack_above; [| rewrite u64_lit; unfold EA in *; lia | rewrite u64_lit; unfold EA in *; [change (Z.of_nat 8) with 8|]; lia].
      unfold argv, envp, execfn, top.
      rewrite <- n_to_le_8_spec.
      rewrite <- (read_envp_ptr_k SEGS Sv48 inp mbase ph entry sp brk rdraw Hvl Hlau Hsp_hi k Hk).
      f_equal. rewrite word_add_nat. f_equal. unfold envp_off, EA, argc, argv, envp, usp. lia.
    - rewrite u64_lit; unfold EA in *; [change (Z.of_nat 8) with 8|]; lia.
    - intros a Ha. rewrite u64_lit in Ha by (unfold EA in *; lia). change (Z.of_nat 8) with 8 in Ha. apply HM. lia.
  Qed.

  Lemma rd_envp_null : forall M,
    (forall a : word, EA <= bv_unsigned a < EA + 8 * envc + 8 -> M a = wrap_mem inp mbase ph entry sp rdraw a) ->
    rdn SEGS M (Z_to_bv 64 (EA + 8 * Z.of_nat (length envp))) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 0)).
  Proof using SEGS ph inp mbase entry sp brk rdraw Hva Hve Hvl Hlau Hsp_lo Hsp_hi. ltac2:(PinC.pin_clear [@SEGS; @ph;
    @inp; @mbase; @entry; @sp; @brk; @rdraw; @Hva; @Hve; @Hvl; @Hlau; @Hsp_lo; @Hsp_hi; @EA; @envc; @argv; @envp;
    @execfn; @top; @argc; @usp; @a]).
    intros M HM. pose proof len_av. pose proof len_ev. pose proof usp_lo. pose proof usp_hi.
    rewrite (rdn_ext SEGS 8 M (wrap_mem inp mbase ph entry sp rdraw)).
    - rewrite rdn_wrap_stack_above; [| rewrite u64_lit; unfold EA, envc in *; lia | rewrite u64_lit; unfold EA, envc in *; [change (Z.of_nat 8) with 8|]; lia].
      unfold argv, envp, execfn, top.
      rewrite <- n_to_le_8_spec.
      rewrite <- (read_envp_null SEGS Sv48 inp mbase ph entry sp brk rdraw Hvl Hlau Hsp_hi).
      f_equal. rewrite word_add_nat. f_equal. unfold envp_off, EA, argc, argv, envp, usp. lia.
    - rewrite u64_lit; unfold EA, envc in *; [change (Z.of_nat 8) with 8|]; lia.
    - intros a Ha. rewrite u64_lit in Ha by (unfold EA, envc in *; lia). change (Z.of_nat 8) with 8 in Ha. apply HM. unfold envc. lia.
  Qed.

  Lemma rd_str0_j : forall M j, (j <= length s0)%nat ->
    (forall a : word, STR0 <= bv_unsigned a <= STR0 + Z.of_nat (length s0) -> M a = wrap_mem inp mbase ph entry sp rdraw a) ->
    rdn SEGS M (Z_to_bv 64 (STR0 + Z.of_nat j)) 1 = Some [byte_at s0 j].
  Proof using SEGS rz SINV ph inp mbase entry sp brk rdraw Hva Hve Hlau Hsp_lo Hsp_hi SINV_vals SINV_envp SINV_str0.
    ltac2:(PinC.pin_clear [@SEGS; @rz; @SINV; @ph; @inp; @mbase; @entry; @sp; @brk; @rdraw; @Hva; @Hve; @Hlau; @Hsp_lo;
    @Hsp_hi; @SINV_vals; @SINV_envp; @SINV_str0; @s0; @argv; @envp; @execfn; @top; @a]).
    intros M j Hj HM. pose proof len_av. pose proof len_ev. pose proof usp_lo. pose proof usp_hi. pose proof len_s0.
    pose proof bsb_nw. pose proof str0_hi. pose proof str0_ge. pose proof str0_nw.
    rewrite (rdn_ext SEGS 1 M (wrap_mem inp mbase ph entry sp rdraw)).
    - rewrite rdn_wrap_stack_above; [| rewrite u64_lit; lia | rewrite u64_lit; [change (Z.of_nat 1) with 1|]; lia].
      unfold byte_at, s0, argv, envp, execfn, top.
      rewrite <- (read_argv_byte_k Sv48 SEGS inp mbase ph entry sp brk rdraw 0 j Hlau ltac:(destruct Hva as [Hl _]; lia) Hj).
      f_equal. rewrite STR0_eq, word_add_nat, u64_lit by lia. reflexivity.
    - rewrite u64_lit; [change (Z.of_nat 1) with 1|]; lia.
    - intros a Ha. rewrite u64_lit in Ha by lia. change (Z.of_nat 1) with 1 in Ha. apply HM. lia.
  Qed.

  Lemma envp_ptr_nz : forall k, (k < length envp)%nat ->
    bv_unsigned (cat_envp_ptr top argv envp execfn k) <> 0.
  Proof using ph inp mbase entry sp brk rdraw Hvl Hlau Hsp_lo Hsp_hi. ltac2:(PinC.pin_clear [@ph; @inp; @mbase; @entry;
    @sp; @brk; @rdraw; @Hvl; @Hlau; @Hsp_lo; @Hsp_hi]).
    intros k Hk.
    exact (cat_envp_ptr_nz Sv48 inp mbase ph entry sp brk rdraw Hvl Hlau Hsp_lo Hsp_hi k Hk).
  Qed.


  Theorem x_sound_envscan : x_stmt SEGS VSEGS A nx0 LIMIT rz SINV argH FS0 XEnvScan.
  Proof using SEGS VSEGS VSEGS_nx A nx0 LIMIT rz SINV argH FS0 SEGS_wx SEGS_in_hull HULL_ok SINV_frame we1 we2 we3 Xenv
    Fe1 Fe2 Fe3 Ee De1 De2 De3 ph inp mbase entry sp brk rdraw Hva Hve Hvl Hlau Hsp_lo Hsp_hi SINV_vals SINV_sp0
    SINV_envp. ltac2:(PinC.pin_clear [@SEGS; @VSEGS; @VSEGS_nx; @A; @nx0; @LIMIT; @rz; @SINV; @argH; @FS0; @SEGS_wx;
    @SEGS_in_hull; @HULL_ok; @SINV_frame; @we1; @we2; @we3; @Xenv; @Fe1; @Fe2; @Fe3; @Ee; @De1; @De2; @De3; @ph; @inp;
    @mbase; @entry; @sp; @brk; @rdraw; @Hva; @Hve; @Hvl; @Hlau; @Hsp_lo; @Hsp_hi; @SINV_vals; @SINV_sp0; @SINV_envp;
    @EA; @a; @envc; @envp; @top; @argv; @execfn]).
    intros args cs cs' E R FULL model T HC _ Hn Hk. cbn [node_x] in Hn. unfold node_envscan in Hn.
    destruct (Z.eqb (pc cs) (x_envscan A) && len_eqb (kn cs) (reg cs 9) e_envp)%bool eqn:Hc; [|discriminate].
    injection Hn as <-. apply andb_prop in Hc as [Hpc Heq]. apply Z.eqb_eq in Hpc.
    pose proof len_av as Lav. pose proof len_ev as Lev. pose proof usp_lo as U1. pose proof usp_hi as U2.
    destruct Xenv as (X1 & X2 & X3). destruct Ee as (Ee1 & Ee2 & Ee3).
    pose proof (co_sinv _ _ _ _ _ _ _ _ _ _ _ HC) as HS.
    destruct (SINV_vals E FULL HS) as (V1 & V2 & V3).
    pose proof (len_eqb_sound SEGS E _ (kn cs) (reg cs 9) e_envp (co_know _ _ _ _ _ _ _ _ _ _ _ HC) Heq) as H9e.
    pose proof (reg_sound SEGS A LIMIT SINV argH FS0 E cs R FULL model 9 HC ltac:(lia)) as H9.
    replace (Z_to_bv 5 (Z.of_nat 9)) with (9%bv : bv 5) in H9 by (apply bv_eq; reflexivity). rewrite H9e in H9.
    assert (H9' : getr R 9%bv = Z_to_bv 64 (EA + 8 * Z.of_nat 0)).
    { rewrite H9. apply bv_eq. rewrite u64_lit by (unfold EA; lia). unfold uE in V1. rewrite V1. lia. }
    set (H2 := Hv E cs model).
    set (ms := mkst R (Z_to_bv 64 (pc cs)) FULL (seg_rom (SEGS ++ VSEGS))).
    assert (HM : forall a : word, EA <= bv_unsigned a < EA + 8 * envc + 8 -> mrestrict H2 FULL a = wrap_mem inp mbase ph entry sp rdraw a).
    { intros a Ha. unfold H2. rewrite mrestrict_Hv_high by (unfold atop; rewrite (co_top _ _ _ _ _ _ _ _ _ _ _ HC), (SINV_sp0 E FULL HS); unfold EA in *; lia). eapply SINV_envp; [exact HS | exact Ha]. }
    destruct (env_loop SEGS (x_envscan A) we1 we2 we3 ltac:(lia) Fe1 Fe2 Fe3 Ee1 Ee2 Ee3 De1 De2 De3
                (mrestrict H2 FULL) (seg_rom (SEGS ++ VSEGS)) EA (length envp) (cat_envp_ptr top argv envp execfn)
                ltac:(unfold EA, envc in *; lia)
                ltac:(intros k Kk; split; [apply rd_envp_k; [exact Kk | exact HM] | apply (envp_ptr_nz k Kk)])
                (rd_envp_null _ HM) (length envp) 0%nat R ltac:(lia) H9') as [R' [Hms Hpost]].
    unfold cfg_of. fold ms.
    assert (Hms' : msteps SEGS (restrict H2 ms) (mkst R' (Z_to_bv 64 (x_envscan A + 12)) (mrestrict H2 FULL) (seg_rom (SEGS ++ VSEGS)))).
    { unfold ms. rewrite restrict_mkst, Hpc. exact Hms. }
    apply (srz_msteps_restricted_T SEGS H2 (H_off_segments_vis E cs model) SEGS_wx VSEGS VSEGS_nx (allowA A E cs)
             ms _ model T (lazy_cover_vis E cs R FULL model HC) (A_wf_allowA' A E cs)
             (co_minv _ _ _ _ _ _ _ _ _ _ _ HC) (co_halt _ _ _ _ _ _ _ _ _ _ _ HC) Hms').
    intros model' Hinv' Hsame Hclean.
    change (unrestrict H2 (ms_mem ms) (mkst R' (Z_to_bv 64 (x_envscan A + 12)) (mrestrict H2 FULL) (seg_rom (SEGS ++ VSEGS))))
      with (mkst R' (Z_to_bv 64 (x_envscan A + 12)) (munrestrict H2 FULL (mrestrict H2 FULL)) (seg_rom (SEGS ++ VSEGS))).
    rewrite munrestrict_mrestrict.
    specialize (Hk E R' FULL model' (conj (env_agree_refl nx0 E) (env_agree_refl (nxt cs) E))).
    unfold cfg_of, pc in Hk. cbn [set_pc set_reg with_ss a_ss mk_ss s_pc] in Hk. rewrite X3 in Hk.
    apply Hk; [| apply (same_but_materialized_frame _ _ Hsame)].
    unfold set_pc, set_reg. rewrite !a_ss_with_ss, !with_ss_idem. cbn [s_regs s_know s_next].
    eapply cs_ok_frame; [exact SINV_frame | exact HC | exact Hsame | exact Hinv' | | reflexivity | exact (co_know _ _ _ _ _ _ _ _ _ _ _ HC) | intros; reflexivity].
    cbn [s_regs]. destruct Hpost as (P9 & P10 & Pag).
    eapply (regs_ok_post2 E _ R R' 9 9%bv _ 10 10%bv); [exact (co_regs _ _ _ _ _ _ _ _ _ _ _ HC) | lia | lia | lia | reflexivity | reflexivity | | |].
    - rewrite P9. unfold eadd, escale. rewrite !mkAlu_denot, mkMd_denot, !edenot_lit. fold (reg cs 9). rewrite H9e.
      apply bv_eq. rewrite !u_add64, u_mul64, !u64_lit by lia. cbn [edenot]. rewrite V2, u64_lit by lia. unfold uE in V1. rewrite V1.
      rewrite (Z.mod_small (8 * envc)) by lia. rewrite (Z.mod_small (8 * envc + 8)) by lia.
      rewrite Z.mod_small by (unfold EA; lia). unfold envc. lia.
    - rewrite P10. rewrite edenot_lit. reflexivity.
    - intros r N1 N2. apply (Pag r). intros [H|H]; [exact (N1 H) | exact (N2 H)].
  Qed.


  Theorem x_sound_pnscan : x_stmt SEGS VSEGS A nx0 LIMIT rz SINV argH FS0 XPnScan.
  Proof using SEGS VSEGS VSEGS_nx A nx0 LIMIT rz SINV argH FS0 SEGS_wx SEGS_in_hull HULL_ok argH_high argH_agree
    SINV_frame SINV_agree wp0 wp1 wp2 wp3 wp4 Xpn Fp0 Fp1 Fp2 Fp3 Fp4 Ep Dp0 Dp1 Dp2 Dp3 Dp4 ph inp mbase entry sp brk
    rdraw Hva Hve Hlau Hsp_lo Hsp_hi SINV_vals SINV_sp0 SINV_envp SINV_str0. ltac2:(PinC.pin_clear [@SEGS; @VSEGS;
    @VSEGS_nx; @A; @nx0; @LIMIT; @rz; @SINV; @argH; @FS0; @SEGS_wx; @SEGS_in_hull; @HULL_ok; @argH_high; @argH_agree;
    @SINV_frame; @SINV_agree; @wp0; @wp1; @wp2; @wp3; @wp4; @Xpn; @Fp0; @Fp1; @Fp2; @Fp3; @Fp4; @Ep; @Dp0; @Dp1; @Dp2;
    @Dp3; @Dp4; @ph; @inp; @mbase; @entry; @sp; @brk; @rdraw; @Hva; @Hve; @Hlau; @Hsp_lo; @Hsp_hi; @SINV_vals;
    @SINV_sp0; @SINV_envp; @SINV_str0; @STR0; @a; @s0]).
    intros args cs cs' E R FULL model T HC _ Hn Hk. cbn [node_x] in Hn. unfold node_pnscan in Hn.
    destruct (reg_lit cs 10) as [p|] eqn:Hp10; [|discriminate].
    destruct (reg_lit cs 12) as [c|] eqn:Hp12; [|discriminate].
    destruct c as [|pc|pc]; try discriminate.
    do 6 (destruct pc as [pc|pc|]; try discriminate).
    lazymatch type of Hn with (if ?cnd then _ else _) = _ => destruct cnd eqn:Hc; [|discriminate] end.
    injection Hn as <-.
    apply andb_prop in Hc as [Hc Hfresh]. apply andb_prop in Hc as [Hc Hhi]. apply andb_prop in Hc as [Hc Hlo].
    apply andb_prop in Hc as [Hc Hwr]. apply andb_prop in Hc as [Hpc Heq].
    apply Z.eqb_eq in Hpc. apply Z.leb_le in Hlo. apply Z.leb_le in Hhi.
    pose proof len_av as Lav. pose proof len_ev as Lev. pose proof usp_lo as U1. pose proof usp_hi as U2. pose proof len_s0 as Ls0.
    pose proof str0_ge as Sge. pose proof str0_nw as Snw. pose proof bsb_nw as Snb.
    destruct Xpn as (X1 & X2 & X3). destruct Ep as (Ep0 & Ep1 & Ep2 & Ep3 & Ep4).
    pose proof HULL_ok as HU; unfold hull_ok in HU; destruct HU as (HU0 & HU1 & HU2 & HU3).
    pose proof (co_sinv _ _ _ _ _ _ _ _ _ _ _ HC) as HS.
    destruct (SINV_vals E FULL HS) as (V1 & V2 & V3).
    pose proof (co_know _ _ _ _ _ _ _ _ _ _ _ HC) as HK.
    destruct (reg_lit_sound SEGS A LIMIT SINV argH FS0 E cs R FULL model 10 p HC ltac:(lia) Hp10) as [H10 Hpr].
    replace (Z_to_bv 5 (Z.of_nat 10)) with (10%bv : bv 5) in H10 by (apply bv_eq; reflexivity).
    destruct (reg_lit_sound SEGS A LIMIT SINV argH FS0 E cs R FULL model 12 _ HC ltac:(lia) Hp12) as [H12 _].
    replace (Z_to_bv 5 (Z.of_nat 12)) with (12%bv : bv 5) in H12 by (apply bv_eq; reflexivity).
    pose proof (len_eqb_sound SEGS E _ (kn cs) (reg cs 11) (eaddz (e_str0 rz) 1) HK Heq) as H11e.
    pose proof (reg_sound SEGS A LIMIT SINV argH FS0 E cs R FULL model 11 HC ltac:(lia)) as H11.
    replace (Z_to_bv 5 (Z.of_nat 11)) with (11%bv : bv 5) in H11 by (apply bv_eq; reflexivity). rewrite H11e in H11.
    assert (H11' : getr R 11%bv = Z_to_bv 64 (STR0 + Z.of_nat 0 + 1)).
    { rewrite H11. unfold eaddz. rewrite mkAlu_denot, edenot_lit. apply bv_eq. rewrite u_add64, !u64_lit by lia.
      unfold uE in V3. rewrite V3. rewrite Z.mod_small by lia. lia. }
    destruct (kwritable_sound SEGS E _ (kn cs) (kn cs) (ELit 0) p 8 HK HK Hwr ltac:(lia)) as (HKW & _ & _).
    unfold estart in HKW. cbn [a_base a_off] in HKW. rewrite edenot_lit, u64_lit in HKW by lia. rewrite Z.add_0_l in HKW.
    change (Z.to_nat 8) with 8%nat in HKW.
    set (H2 := Hv E cs model).
    set (M0 := mrestrict H2 FULL).
    set (ms := mkst R (Z_to_bv 64 (pc cs)) FULL (seg_rom (SEGS ++ VSEGS))).
    assert (Hst0 : store_ok SEGS M0 (Z_to_bv 64 p) 8 = true).
    { eapply store_ok_mono; [apply Mr_grows_Hv | exact HKW]. }
    assert (HM : forall a : word, STR0 <= bv_unsigned a <= STR0 + Z.of_nat (length s0) -> M0 a = wrap_mem inp mbase ph entry sp rdraw a).
    { intros a Ha. unfold M0, H2. rewrite mrestrict_Hv_high by (unfold atop; rewrite (co_top _ _ _ _ _ _ _ _ _ _ _ HC), (SINV_sp0 E FULL HS); unfold STR0 in *; lia). eapply SINV_str0; [exact HS | exact Ha]. }
    destruct (pn_loop SEGS (x_pnscan A) wp0 wp1 wp2 wp3 wp4 ltac:(lia) Fp0 Fp1 Fp2 Fp3 Fp4 Ep0 Ep1 Ep2 Ep3 Ep4 Dp0 Dp1 Dp2 Dp3 Dp4
                M0 (seg_rom (SEGS ++ VSEGS)) p STR0 s0
                ltac:(unfold KHI in *; lia) ltac:(lia) ltac:(left; unfold KHI in *; lia)
                (valid_argv_str_nz (in_argv inp) 0 Hva ltac:(destruct Hva as [Hl _]; lia))
                (fun j Hj => rd_str0_j M0 j Hj HM) Hst0
                s0 0%nat R M0 eq_refl ltac:(lia) H10 H11' H12 (cellrel_refl M0 p)) as (R' & M' & Hms & Hpost & HM').
    unfold cfg_of. fold ms.
    assert (Hms' : msteps SEGS (restrict H2 ms) (mkst R' (Z_to_bv 64 (x_pnscan A + 12)) M' (seg_rom (SEGS ++ VSEGS)))).
    { unfold ms. rewrite restrict_mkst, Hpc. exact Hms. }
    apply (srz_msteps_restricted_T SEGS H2 (H_off_segments_vis E cs model) SEGS_wx VSEGS VSEGS_nx (allowA A E cs)
             ms _ model T (lazy_cover_vis E cs R FULL model HC) (A_wf_allowA' A E cs)
             (co_minv _ _ _ _ _ _ _ _ _ _ _ HC) (co_halt _ _ _ _ _ _ _ _ _ _ _ HC) Hms').
    intros model' Hinv' Hsame Hclean.
    change (unrestrict H2 (ms_mem ms) (mkst R' (Z_to_bv 64 (x_pnscan A + 12)) M' (seg_rom (SEGS ++ VSEGS))))
      with (mkst R' (Z_to_bv 64 (x_pnscan A + 12)) (munrestrict H2 FULL M') (seg_rom (SEGS ++ VSEGS))).
    set (FULL' := munrestrict H2 FULL M').
    assert (HF : forall a : word, bv_unsigned a < p \/ p + 8 <= bv_unsigned a -> FULL' a = FULL a).
    { intros a Ha. unfold FULL', munrestrict. destruct (H2 a) eqn:H2a; [reflexivity|].
      destruct HM' as [HM1 _]. rewrite (HM1 a Ha). unfold M0, mrestrict. rewrite H2a. reflexivity. }
    set (v := nxt cs). set (E' := ext1 E v (getr R' 11%bv)).
    assert (Hag : env_agree v E E') by apply ext1_agree.
    destruct (fresh_ok_parts nx0 cs Hfresh) as (Fsr & Fkn & Fmaps & Fallow & Fbrk & Ffd & Fle).
    pose proof (cs_ok_agree SEGS A nx0 LIMIT SINV argH argH_agree SINV_agree FS0 E E' cs R FULL model Hag Hfresh HC) as HC'.
    pose proof (hid_agree A nx0 argH argH_agree v E E' cs model Hag Fle Fallow) as Hhid.
    specialize (Hk E' R' FULL' model' (conj (env_agree_le nx0 v E E' Hag Fle) Hag)).
    unfold cfg_of, pc in Hk. cbn [a_ss with_ss mk_ss s_pc] in Hk. rewrite X3 in Hk.
    apply Hk; [| apply (same_but_materialized_frame _ _ Hsame)].
    eapply cs_ok_frame; [exact SINV_frame | exact HC' | exact Hsame | | | reflexivity | |].
    - rewrite (allowA_agree A v E E' cs Hag Fallow). exact Hinv'.
    - cbn [s_regs]. destruct Hpost as (P11 & P13 & Pag).
      eapply (regs_ok_post2 E' _ R R' 11 11%bv _ 13 13%bv); [exact (co_regs _ _ _ _ _ _ _ _ _ _ _ HC') | lia | lia | lia | reflexivity | reflexivity | | |].
      + cbn [edenot]. unfold E'. rewrite ext1_at. reflexivity.
      + rewrite P13, edenot_lit. reflexivity.
      + intros r N1 N2. apply (Pag r). intros [H|H]; [exact (N1 H) | exact (N2 H)].
    - cbn [s_know]. unfold Mr. rewrite Hhid.
      apply (know_ok_havoc SEGS E' (mrestrict (hid A argH E cs model) FULL)).
      + apply kimg_cut_sound. pose proof (co_know _ _ _ _ _ _ _ _ _ _ _ HC') as HK'. unfold Mr in HK'. rewrite Hhid in HK'. exact HK'.
      + intros x Hx. unfold estart, elenZ in Hx. cbn [a_base a_off edenot] in Hx. rewrite !u64_lit in Hx by lia.
        unfold mrestrict. rewrite HF by lia. reflexivity.
      + intros x Hx. unfold mrestrict in *. destruct (hid A argH E cs model x) eqn:Hh; [exact Hx|].
        unfold FULL', munrestrict. unfold hid in Hh. apply orb_false_iff in Hh as [_ Hvx].
        unfold H2 at 1. unfold Hv. rewrite Hvx. cbn [negb].
        destruct HM' as [_ HM2]. apply HM2. unfold M0, mrestrict, H2, Hv. rewrite Hvx. cbn [negb]. exact Hx.
    - intros a Ha. rewrite Hhid in Ha. unfold hid in Ha. apply orb_prop in Ha as [Ha|Ha].
      + apply HF. right. pose proof (argH_high E a Ha). unfold CEIL, KHI in *. lia.
      + unfold FULL', munrestrict. unfold H2 at 1. unfold Hv. rewrite Ha. reflexivity.
  Qed.

End NodesD.

Lemma some_inj_acs : forall a b : acs, Some a = Some b -> a = b.
Proof. intros a b H. exact (f_equal (fun o => match o with Some x => x | None => a end) H). Qed.

Section LayoutSound.
  Variable SEGS : list Segment.
  (* SEGS is the checker's list; the run reads SEGS ++ VSEGS *)
  Variable VSEGS : list Segment.
  Hypothesis VSEGS_nx : Forall (fun s => seg_executable s = false) VSEGS.
  Variable A : atable.
  Variable nx0 : nat.
  Variable LIMIT : Z.
  Variable rz : Z.
  Variable SINV : env -> (word -> option byte) -> Prop.
  Variable argH : env -> word -> bool.
  Variable FS0 : Fs.Fs.

  Lemma e_argv1w_ge2 : forall E, 2 <= bv_unsigned (ev E V_ARGC) -> edenot E (e_argv1w rz) = edenot E (e_str1 rz).
  Proof using rz. ltac2:(PinC.pin_clear [@rz]).
    intros E H. unfold e_argv1w. cbn [edenot]. apply bv_eq. rewrite u_mul64, u_sltu64, u64_lit by lia.
    replace (1 <? bv_unsigned (ev E V_ARGC)) with true by (symmetry; apply Z.ltb_lt; lia).
    pose proof (u64_range (edenot E (e_str1 rz))). rewrite Z.mul_1_l. apply Z.mod_small. lia.
  Qed.

  Lemma e_argv1w_le1 : forall E, bv_unsigned (ev E V_ARGC) <= 1 -> edenot E (e_argv1w rz) = edenot E (ELit 0).
  Proof using rz. ltac2:(PinC.pin_clear [@rz]).
    intros E H. unfold e_argv1w. cbn [edenot]. apply bv_eq. rewrite u_mul64, u_sltu64, !u64_lit by lia.
    replace (1 <? bv_unsigned (ev E V_ARGC)) with false by (symmetry; apply Z.ltb_ge; lia).
    reflexivity.
  Qed.

  Lemma kw_argv1_respell : forall E M v v',
    kentry_ok SEGS E M (kw_argv1 v) -> edenot E v' = edenot E v -> kentry_ok SEGS E M (kw_argv1 v').
  Proof using SEGS. ltac2:(PinC.pin_clear [@SEGS]). intros E M v v' HK Hv. unfold kw_argv1 in *. cbn [kentry_ok] in *.
    rewrite Hv. exact HK. Qed.

  Theorem x_sound_layout : x_stmt SEGS VSEGS A nx0 LIMIT rz SINV argH FS0 XLayout.
  Proof using SEGS VSEGS A nx0 LIMIT rz SINV argH FS0. ltac2:(PinC.pin_clear [@SEGS; @VSEGS; @A; @nx0; @LIMIT; @rz;
    @SINV; @argH; @FS0]).
    intros args cs cs' E R FULL model T HC _ Hn Hk. cbn [node_x] in Hn. unfold node_layout in Hn.
    destruct (existsb (kentry_eqb (kw_argv1 (e_argv1w rz))) (kn cs)) eqn:Hex; [|discriminate]. cbn [negb] in Hn.
    pose proof (co_know _ _ _ _ _ _ _ _ _ _ _ HC) as HK.
    apply existsb_exists in Hex as [K0 [Hin Heqb]]. apply kentry_eqb_eq in Heqb. subst K0.
    pose proof (proj1 (Forall_forall _ _) HK _ Hin) as HK0.
    assert (HK' : know_ok SEGS E (Mr A argH E cs model FULL)
                    (List.filter (fun K => negb (kentry_eqb (kw_argv1 (e_argv1w rz)) K)) (kn cs)))
      by (apply know_ok_filter; exact HK).
    assert (FIN : forall v, edenot E v = edenot E (e_argv1w rz) ->
                  cs' = set_kn cs (kw_argv1 v :: List.filter (fun K => negb (kentry_eqb (kw_argv1 (e_argv1w rz)) K)) (kn cs)) ->
                  srealizes (SEGS ++ VSEGS) (cfg_of (SEGS ++ VSEGS) R (pc cs) FULL model) T).
    { intros v Hv ->. specialize (Hk E R FULL model (conj (env_agree_refl nx0 E) (env_agree_refl (nxt cs) E))).
      rewrite pc_set_kn in Hk. apply Hk; [|reflexivity].
      apply cs_ok_set_kn; [exact HC|]. constructor; [|exact HK'].
      eapply kw_argv1_respell; [exact HK0 | exact Hv]. }
    destruct args as [|[z| | | | | | |] [|e2 l2]]; try discriminate; destruct z as [|pz|pz]; try discriminate;
      try (destruct pz; try discriminate).
    -
      destruct (xhi (kn cs) (EVar V_ARGC)) as [hi|] eqn:Hhi; [|discriminate].
      destruct (Z.leb hi 1) eqn:Hle; [|discriminate]. apply Z.leb_le in Hle. apply some_inj_acs in Hn.
      pose proof (xhi_sound SEGS E _ (kn cs) (EVar V_ARGC) hi HK Hhi) as B. cbn [edenot] in B.
      apply (FIN (ELit 0)); [|symmetry; exact Hn]. symmetry. apply e_argv1w_le1. lia.
    -
      destruct (xlo (kn cs) (EVar V_ARGC)) as [lo|] eqn:Hlo; [|discriminate].
      destruct (Z.leb 2 lo) eqn:Hle; [|discriminate]. apply Z.leb_le in Hle. apply some_inj_acs in Hn.
      pose proof (xlo_sound SEGS E _ (kn cs) (EVar V_ARGC) lo HK Hlo) as B. cbn [edenot] in B.
      apply (FIN (e_str1 rz)); [|symmetry; exact Hn]. symmetry. apply e_argv1w_ge2. lia.
  Qed.
End LayoutSound.
End AsanNodesStartX.

Module AsanNodesStartXInit.
(* AsanNodesStartXInit: this library's text, with the edits that linux-process-semantics made to
   theories/Common/AsanNodesStartXInit.v *)

Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.PropExec.
Import AsanTraceLemmasAndSymbolicSteps_CatExec.CatExec AsanTraceLemmas_Writes.CatSim
  AsanTraceLemmasAndSymbolicSteps_CatExec.SeqExec
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.StoreOk
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.ShapeAlg
  AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame.SpinAlg
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.AgentLib AsanAcct
  AsanSymbolicStepsAndStartupPlan.AsanAcctShape.
Import AxSymExec3 AxSymExec3Sound AsanSymbolicStepsAndStartupPlan.AxSymRun3 AsanPlanCore AsanPlan
  AsanStartupPlanAndTraceLemmas.AsanPlanSound AsanInit.
Import AsanNodesAux AsanStartLoops AsanNodesStartX.
Import AsanCeil.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Lemma nb_lt_e_str0 : forall b, nb_lt NX0 (e_str0 (rseq_z b)) = true.
Proof. intros [|]; reflexivity. Qed.

Section GenericInit.
  Variable segs : list Segment.
  (* segs is the checker's list; the run reads segs ++ vsegs *)
  Variable vsegs : list Segment.
  Hypothesis VSEGS_nx : Forall (fun s => seg_executable s = false) vsegs.
  Variable A : atable.
  Variable ph : PhdrInfo.
  Hypothesis SEGS_wx : wx_segs_nowrap segs.
  Hypothesis SEGS_in_hull : forall a : word, in_hull A (bv_unsigned a) = false -> find_segment segs (bv_unsigned a) 1 = None.
  Hypothesis HULL_ok : hull_ok A.

  Variables we1 we2 we3 wp0 wp1 wp2 wp3 wp4 : bv 32.
  Hypothesis Xenv : 0 <= x_envscan A /\ x_envscan A + 12 < 2 ^ 64 /\ x_envscan_k A = x_envscan A + 12.
  Hypothesis Fe1 : fetch_word segs (Z_to_bv 64 (x_envscan A)) = Some we1.
  Hypothesis Fe2 : fetch_word segs (Z_to_bv 64 (x_envscan A + 4)) = Some we2.
  Hypothesis Fe3 : fetch_word segs (Z_to_bv 64 (x_envscan A + 8)) = Some we3.
  Hypothesis Ee : is_ecall we1 = false /\ is_ecall we2 = false /\ is_ecall we3 = false.
  Hypothesis De1 : decode_any we1 = Some (Load SZ8 true 10 9 0, 4%Z).
  Hypothesis De2 : decode_any we2 = Some (OpImm ALU_ADD 9 9 8, 4%Z).
  Hypothesis De3 : decode_any we3 = Some (Branch BC_NE 10 0 8184, 4%Z).
  Hypothesis Xpn : 8 <= x_pnscan A /\ x_pnscan A + 12 < 2 ^ 64 /\ x_pnscan_k A = x_pnscan A + 12.
  Hypothesis Fp0 : fetch_word segs (Z_to_bv 64 (x_pnscan A - 8)) = Some wp0.
  Hypothesis Fp1 : fetch_word segs (Z_to_bv 64 (x_pnscan A - 4)) = Some wp1.
  Hypothesis Fp2 : fetch_word segs (Z_to_bv 64 (x_pnscan A)) = Some wp2.
  Hypothesis Fp3 : fetch_word segs (Z_to_bv 64 (x_pnscan A + 4)) = Some wp3.
  Hypothesis Fp4 : fetch_word segs (Z_to_bv 64 (x_pnscan A + 8)) = Some wp4.
  Hypothesis Ep : is_ecall wp0 = false /\ is_ecall wp1 = false /\ is_ecall wp2 = false /\ is_ecall wp3 = false /\ is_ecall wp4 = false.
  Hypothesis Dp0 : decode_any wp0 = Some (Store SZ8 10 11 0, 4%Z).
  Hypothesis Dp1 : decode_any wp1 = Some (OpImm ALU_ADD 11 11 1, 4%Z).
  Hypothesis Dp2 : decode_any wp2 = Some (Load SZ1 false 13 11 4095, 4%Z).
  Hypothesis Dp3 : decode_any wp3 = Some (Branch BC_EQ 13 12 8180, 4%Z).
  Hypothesis Dp4 : decode_any wp4 = Some (Branch BC_NE 13 0 8180, 4%Z).

  Variable apc : N.
  Variable sp : word.
  Variable rdraw : EntryDraw.
  Variable brk0 mbase : word.
  Variable argv envp : list (list byte).
  Variable fs : Fs.Fs.
  Variable stdin : InputStream.
  Variable FS0 : Fs.Fs.
  Variable uid gid : word.
  Variable hw : word.
  Variable groups : list word.
  Variable net : NetQueue.
  Variable kb : KernelBuild.
  (* the launch input's free fields, as AsanInit takes them *)
  Variables nof sigm : word.
  Variable abt : bool.
  Variable urnd : InputStream.
  Variable efn : list byte.
  Variable sigdef : bool.

  Let INP := inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef.
  Let entryw := Z_to_bv 64 (Z.of_N apc).

  Hypothesis Hsp : valid_sp sp.
  Hypothesis Hva : valid_argv argv.
  Hypothesis Hve : valid_envp envp.
  Hypothesis IMG : img_facts segs A ph.
  Hypothesis Hapc : Z.of_N apc = a_entry A.
  Hypothesis Hbrk : valid_brk segs brk0.
  Hypothesis Hmb : valid_mmap_base mbase.
  Hypothesis Huid : valid_id uid.
  Hypothesis Hfit : entry_stack_fits sp argv envp.
  Hypothesis Hlaunch : valid_launch INP.
  Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase rdraw) INP.

  Variable SINV : env -> (word -> option byte) -> Prop.
  Hypothesis SINV_SINV0 : forall E M, SINV E M ->
    SINV0 ph apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef E M.
  Hypothesis SINV_frame : forall E M M', (forall a, argH0 sp rdraw argv envp kb efn E a = true -> M' a = M a) -> SINV E M -> SINV E M'.
  Variable nx0 : nat.
  Hypothesis Hnx0 : (NX0 <= nx0)%nat.
  Hypothesis SINV_agree : forall E E' M, env_agree nx0 E E' -> SINV E M -> SINV E' M.

  Lemma argH0_agree_nx : forall E E' (a : word), env_agree nx0 E E' ->
    argH0 sp rdraw argv envp kb efn E a = argH0 sp rdraw argv envp kb efn E' a.
  Proof using apc sp rdraw argv envp kb efn nx0 Hnx0. ltac2:(PinC.pin_clear [@apc; @sp; @rdraw; @argv; @envp; @kb; @efn;
    @nx0; @Hnx0]). intros E E' a [Hag Hb]. apply (argH0_agree sp rdraw argv envp kb efn). split; [|exact Hb]. intros n
    Hn. apply Hag. lia. Qed.

  Let usp := bv_unsigned sp.
  Let argc := Z.of_nat (length argv).
  Let envc := Z.of_nat (length envp).
  Let s0 := nth 0 argv [].

  (* the first argument with its NUL fits in the argument bytes *)
  Lemma s0_fits : Z.of_nat (length s0) + 1 <= total_arg_bytes argv.
  Proof using ph apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net kb nof sigm abt urnd efn sigdef Hva
    Hfit Hlaunch Hlau SINV SINV_SINV0 SINV_frame nx0 Hnx0. ltac2:(PinC.pin_clear [@ph; @apc; @sp; @rdraw; @brk0; @mbase;
    @argv; @envp; @fs; @stdin; @uid; @gid; @hw; @groups; @net; @kb; @nof; @sigm; @abt; @urnd; @efn; @sigdef; @Hva;
    @Hfit; @Hlaunch; @Hlau; @SINV; @SINV_SINV0; @SINV_frame; @nx0; @Hnx0; @s0]).
    unfold s0. rewrite total_arg_bytes_Z. destruct argv as [|a r]; [destruct Hva as [H _]; cbn in H; lia|].
    cbn [nth]. rewrite total_arg_bytes_cons. lia.
  Qed.
  Let rseq := kb_rseq kb.
  Let RZ := rseq_z rseq.
  Let execfn := in_execfn INP.
  Let top := ed_top rdraw.
  Let STR0 := usp + Z.of_nat (cat_string_off rseq sp top argv envp execfn).

  Lemma sp_lo : sp_window_lo <= bv_unsigned sp.
  Proof using sp Hsp. ltac2:(PinC.pin_clear [@sp; @Hsp]). destruct Hsp as [H _]. exact H. Qed.
  Lemma sp_hi : bv_unsigned sp <= sp_window_hi.
  Proof using sp Hsp. ltac2:(PinC.pin_clear [@sp; @Hsp]). destruct Hsp as (_ & H & _). exact H. Qed.
  Lemma inp_argv' : in_argv INP = argv.   Proof using argv envp fs stdin uid gid hw groups net kb nof sigm abt urnd efn
    sigdef. ltac2:(PinC.pin_clear [@argv; @envp; @fs; @stdin; @uid; @gid; @hw; @groups; @net; @kb; @nof; @sigm; @abt;
    @urnd; @efn; @sigdef]). reflexivity. Qed.
  Lemma inp_envp' : in_envp INP = envp.   Proof using argv envp fs stdin uid gid hw groups net kb nof sigm abt urnd efn
    sigdef. ltac2:(PinC.pin_clear [@argv; @envp; @fs; @stdin; @uid; @gid; @hw; @groups; @net; @kb; @nof; @sigm; @abt;
    @urnd; @efn; @sigdef]). reflexivity. Qed.

  Lemma str0_split : STR0 = usp + Z.of_nat (block_head_size rseq argv envp)
                                 + Z.of_nat (block_pad_len rseq sp top argv envp execfn).
  Proof using apc sp rdraw argv envp fs stdin uid gid hw groups net kb nof sigm abt urnd efn sigdef nx0 Hnx0.
    ltac2:(PinC.pin_clear [@apc; @sp; @rdraw; @argv; @envp; @fs; @stdin; @uid; @gid; @hw; @groups; @net; @kb; @nof;
    @sigm; @abt; @urnd; @efn; @sigdef; @nx0; @Hnx0; @STR0]). unfold STR0, cat_string_off. rewrite Nat2Z.inj_add. lia.
    Qed.

  Lemma SINV0_vals : forall E M, SINV E M ->
    uE E e_envp = usp + 8 * argc + 16
    /\ ev E V_ENVC = Z_to_bv 64 envc
    /\ uE E (e_str0 RZ) = STR0.
  Proof using ph apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net kb nof sigm abt urnd efn sigdef Hsp
    Hva Hve Hfit Hlau SINV SINV_SINV0 nx0 Hnx0. ltac2:(PinC.pin_clear [@ph; @apc; @sp; @rdraw; @brk0; @mbase; @argv;
    @envp; @fs; @stdin; @uid; @gid; @hw; @groups; @net; @kb; @nof; @sigm; @abt; @urnd; @efn; @sigdef; @Hsp; @Hva; @Hve;
    @Hfit; @Hlau; @SINV; @SINV_SINV0; @nx0; @Hnx0; @usp; @argc; @RZ; @rseq; @top; @execfn; @envc]).
    intros E M HS. apply SINV_SINV0 in HS. destruct HS as [Hev _].
    assert (U1 : uE (E0 sp rdraw brk0 mbase argv envp uid gid hw kb efn) e_envp = usp + 8 * argc + 16)
      by (unfold usp, argc; exact (u_e_envp ph apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net Hsp Hva Hve Hfit nof sigm abt urnd kb efn sigdef Hlau)).
    assert (U3 : uE (E0 sp rdraw brk0 mbase argv envp uid gid hw kb efn) (e_str0 RZ)
                 = usp + Z.of_nat (block_head_size rseq argv envp)
                   + Z.of_nat (block_pad_len rseq sp top argv envp execfn))
      by (unfold usp, rseq, execfn, top; exact (u_e_str0 ph apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net Hsp Hva Hve Hfit nof sigm abt urnd kb efn sigdef Hlau)).
    assert (U2 : uE (E0 sp rdraw brk0 mbase argv envp uid gid hw kb efn) (EVar V_ENVC) = envc)
      by (unfold envc; exact (uE0_envc ph apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net Hsp Hva Hve Hfit nof sigm abt urnd kb efn sigdef Hlau)).
    assert (Hev7 : forall n, (n < NX0)%nat -> ev E n = ev (E0 sp rdraw brk0 mbase argv envp uid gid hw kb efn) n)
      by (intros n Hn; apply Hev; exact Hn).
    unfold uE in *.
    rewrite (edenot_ev_agree NX0 E (E0 sp rdraw brk0 mbase argv envp uid gid hw kb efn) e_envp eq_refl Hev7).
    rewrite (edenot_ev_agree NX0 E (E0 sp rdraw brk0 mbase argv envp uid gid hw kb efn) (e_str0 RZ) (nb_lt_e_str0 rseq) Hev7).
    split; [exact U1|]. split; [|rewrite U3; symmetry; exact str0_split].
    change (ev E V_ENVC) with (edenot E (EVar V_ENVC)).
    rewrite (edenot_ev_agree NX0 E (E0 sp rdraw brk0 mbase argv envp uid gid hw kb efn) (EVar V_ENVC) eq_refl Hev7).
    apply bv_eq. rewrite U2. unfold envc. destruct Hve as [H _]. rewrite u64_lit by lia. reflexivity.
  Qed.

  Lemma SINV0_envp : forall E M (a : word), SINV E M ->
    usp + 8 * argc + 16 <= bv_unsigned a < usp + 8 * argc + 16 + 8 * envc + 8 ->
    M a = wrap_mem INP mbase ph entryw sp rdraw a.
  Proof using ph apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net kb nof sigm abt urnd efn sigdef SINV
    SINV_SINV0 nx0 Hnx0. ltac2:(PinC.pin_clear [@ph; @apc; @sp; @rdraw; @brk0; @mbase; @argv; @envp; @fs; @stdin; @uid;
    @gid; @hw; @groups; @net; @kb; @nof; @sigm; @abt; @urnd; @efn; @sigdef; @SINV; @SINV_SINV0; @nx0; @Hnx0; @usp;
    @argc; @envc]).
    intros E M a HS Ha. apply SINV_SINV0 in HS. destruct HS as [_ HM]. apply HM. unfold argH0. apply orb_true_intro. left.
    apply andb_true_intro. unfold usp, argc, envc in Ha. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
  Qed.

  Lemma SINV0_str0 : forall E M (a : word), SINV E M ->
    STR0 <= bv_unsigned a <= STR0 + Z.of_nat (length s0) ->
    M a = wrap_mem INP mbase ph entryw sp rdraw a.
  Proof using ph apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net kb nof sigm abt urnd efn sigdef Hva
    Hfit Hlau SINV SINV_SINV0 nx0 Hnx0. ltac2:(PinC.pin_clear [@ph; @apc; @sp; @rdraw; @brk0; @mbase; @argv; @envp; @fs;
    @stdin; @uid; @gid; @hw; @groups; @net; @kb; @nof; @sigm; @abt; @urnd; @efn; @sigdef; @Hva; @Hfit; @Hlau; @SINV;
    @SINV_SINV0; @nx0; @Hnx0; @execfn; @usp; @rseq; @top; @s0; @INP]).
    intros E M a HS Ha. apply SINV_SINV0 in HS. destruct HS as [_ HM]. apply HM. unfold argH0. apply orb_true_intro. right.
    assert (HS0 : Z.of_nat (length (nth 0 argv [])) + 1
                  <= Z.of_nat (launch_string_bytes argv envp execfn))
      by (unfold execfn; eapply (s0_in_strings apc sp rdraw argv envp Hva Hfit); eassumption).
    assert (HT : usp + Z.of_nat (block_head_size rseq argv envp)
                 + Z.of_nat (block_pad_len rseq sp top argv envp execfn)
                 + Z.of_nat (launch_string_bytes argv envp execfn) + 8 = bv_unsigned top)
      by (unfold usp, rseq, execfn, top; apply (AsanInit.str0_hi apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef Hlau)).
    rewrite str0_split in Ha. unfold s0 in Ha.
    unfold rseq, execfn, top, usp in Ha, HT, HS0.
    change (in_execfn INP) with efn in Ha, HT, HS0.
    apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
  Qed.

  Lemma argH0_high_sp : forall E (a : word),
    argH0 sp rdraw argv envp kb efn E a = true -> CEIL <= bv_unsigned a.
  Proof using apc sp rdraw argv envp kb efn Hsp Hva. ltac2:(PinC.pin_clear [@apc; @sp; @rdraw; @argv; @envp; @kb; @efn;
    @Hsp; @Hva]). intros E a H. eapply (argH0_high apc sp rdraw argv envp Hsp Hva); eassumption. Qed.

  (* the stack window: the plan's e_sp0 is the entry sp *)
  Lemma SINV0_sp0 : forall E M, SINV E M -> uE E e_sp0 = usp.
  Proof using ph apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net kb nof sigm abt urnd efn sigdef Hsp
    Hva Hve Hfit Hlau SINV SINV_SINV0. ltac2:(PinC.pin_clear [@ph; @apc; @sp; @rdraw; @brk0; @mbase; @argv; @envp; @fs;
    @stdin; @uid; @gid; @hw; @groups; @net; @kb; @nof; @sigm; @abt; @urnd; @efn; @sigdef; @Hsp; @Hva; @Hve; @Hfit;
    @Hlau; @SINV; @SINV_SINV0]).
    intros E M HS. apply SINV_SINV0 in HS. destruct HS as [Hev _].
    assert (Hev7 : forall n, (n < NX0)%nat -> ev E n = ev (E0 sp rdraw brk0 mbase argv envp uid gid hw kb efn) n)
      by (intros n Hn; apply Hev; exact Hn).
    unfold uE. rewrite (edenot_ev_agree NX0 E (E0 sp rdraw brk0 mbase argv envp uid gid hw kb efn) e_sp0 eq_refl Hev7).
    exact (u_e_sp0 ph apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net Hsp Hva Hve Hfit
             nof sigm abt urnd kb efn sigdef Hlau).
  Qed.

  Theorem init_x_sound_envscan :
    x_stmt segs vsegs A nx0 LIMIT RZ SINV (argH0 sp rdraw argv envp kb efn) FS0 XEnvScan.
  Proof using segs vsegs VSEGS_nx A ph SEGS_wx SEGS_in_hull HULL_ok we1 we2 we3 Xenv Fe1 Fe2 Fe3 Ee De1 De2 De3 apc sp
    rdraw brk0 mbase argv envp fs stdin FS0 uid gid hw groups net kb nof sigm abt urnd efn sigdef Hsp Hva Hve Hfit
    Hlaunch Hlau SINV SINV_SINV0 SINV_frame nx0 Hnx0. ltac2:(PinC.pin_clear [@segs; @vsegs; @VSEGS_nx; @A; @ph;
    @SEGS_wx; @SEGS_in_hull; @HULL_ok; @we1; @we2; @we3; @Xenv; @Fe1; @Fe2; @Fe3; @Ee; @De1; @De2; @De3; @apc; @sp;
    @rdraw; @brk0; @mbase; @argv; @envp; @fs; @stdin; @FS0; @uid; @gid; @hw; @groups; @net; @kb; @nof; @sigm; @abt;
    @urnd; @efn; @sigdef; @Hsp; @Hva; @Hve; @Hfit; @Hlaunch; @Hlau; @SINV; @SINV_SINV0; @SINV_frame; @nx0; @Hnx0; @RZ;
    @INP; @entryw]).
    exact (x_sound_envscan segs vsegs VSEGS_nx A nx0 LIMIT RZ SINV (argH0 sp rdraw argv envp kb efn) FS0
              SEGS_wx SEGS_in_hull HULL_ok SINV_frame
              we1 we2 we3 Xenv Fe1 Fe2 Fe3 Ee De1 De2 De3
              ph INP mbase entryw sp brk0 rdraw Hva Hve Hlaunch Hlau sp_lo sp_hi SINV0_vals SINV0_sp0 SINV0_envp).
  Qed.

  Theorem init_x_sound_pnscan :
    x_stmt segs vsegs A nx0 LIMIT RZ SINV (argH0 sp rdraw argv envp kb efn) FS0 XPnScan.
  Proof using segs vsegs VSEGS_nx A ph SEGS_wx SEGS_in_hull HULL_ok wp0 wp1 wp2 wp3 wp4 Xpn Fp0 Fp1 Fp2 Fp3 Fp4 Ep Dp0
    Dp1 Dp2 Dp3 Dp4 apc sp rdraw brk0 mbase argv envp fs stdin FS0 uid gid hw groups net kb nof sigm abt urnd efn sigdef
    Hsp Hva Hve Hfit Hlau SINV SINV_SINV0 SINV_frame nx0 Hnx0 SINV_agree. ltac2:(PinC.pin_clear [@segs; @vsegs;
    @VSEGS_nx; @A; @ph; @SEGS_wx; @SEGS_in_hull; @HULL_ok; @wp0; @wp1; @wp2; @wp3; @wp4; @Xpn; @Fp0; @Fp1; @Fp2; @Fp3;
    @Fp4; @Ep; @Dp0; @Dp1; @Dp2; @Dp3; @Dp4; @apc; @sp; @rdraw; @brk0; @mbase; @argv; @envp; @fs; @stdin; @FS0; @uid;
    @gid; @hw; @groups; @net; @kb; @nof; @sigm; @abt; @urnd; @efn; @sigdef; @Hsp; @Hva; @Hve; @Hfit; @Hlau; @SINV;
    @SINV_SINV0; @SINV_frame; @nx0; @Hnx0; @SINV_agree; @RZ; @INP; @entryw]).
    exact (x_sound_pnscan segs vsegs VSEGS_nx A nx0 LIMIT RZ SINV (argH0 sp rdraw argv envp kb efn) FS0
              SEGS_wx SEGS_in_hull HULL_ok
              argH0_high_sp argH0_agree_nx
              SINV_frame SINV_agree
              wp0 wp1 wp2 wp3 wp4 Xpn Fp0 Fp1 Fp2 Fp3 Fp4 Ep Dp0 Dp1 Dp2 Dp3 Dp4
              ph INP mbase entryw sp brk0 rdraw Hva Hve Hlau sp_lo sp_hi SINV0_vals SINV0_sp0 SINV0_envp SINV0_str0).
  Qed.

  Theorem init_x_sound_layout :
    x_stmt segs vsegs A nx0 LIMIT RZ SINV (argH0 sp rdraw argv envp kb efn) FS0 XLayout.
  Proof using segs vsegs A sp rdraw argv envp FS0 kb efn SINV nx0. ltac2:(PinC.pin_clear [@segs; @vsegs; @A; @sp;
    @rdraw; @argv; @envp; @FS0; @kb; @efn; @SINV; @nx0]). apply x_sound_layout. Qed.
End GenericInit.
End AsanNodesStartXInit.
