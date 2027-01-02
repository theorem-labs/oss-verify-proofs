(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocTree.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZInst ZTarget ZApiL ZHarnessL ZApiC ZHarnessC ZInstC ZTargetC Target Driver Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Exit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Printf_stdio_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Zlib_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Driver_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Drv_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Exit_cb.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Zc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require F_memcpy.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Drv_facts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation usegs := ImageU.usegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.
Ltac rpc := apply ret_pc_even; [lia| reflexivity].

Ltac hba :=
  lazymatch goal with
  | |- rw_cells _ _ ?A _ => match goal with H : rw_cells _ _ A _ |- _ => exact H end
  | |- stk _ _ _ _ => match goal with H : stk _ _ _ _ |- _ => exact H end
  | |- mem_inv _ _ => match goal with H : mem_inv _ _ |- _ => exact H end
  end.

Ltac errlit H TP := rewrite TP in H; cbv delta [MallocRep.wz] in H; rewrite (unsigned_lit MgU.MallocP.RMallocRep.RATP) in H by (unfold MgU.MallocP.RMallocRep.RATP; lia); unfold MgU.MallocP.RMallocRep.RATP in H; cbn [Z.add] in H.
Ltac errgoal TP := rewrite TP; cbv delta [MallocRep.wz]; rewrite (unsigned_lit MgU.MallocP.RMallocRep.RATP) by (unfold MgU.MallocP.RMallocRep.RATP; lia); unfold MgU.MallocP.RMallocRep.RATP; cbn [Z.add].

Ltac adp_by_hyps :=
  unfold adp_cells, RINIT_FLAG, RIN_CB, RATX_FIN, RATX_LOCK, RATX_HEAD, RATX_A0, RATX_BUILTIN, R_CALL, R_AEF_GUARD; cbn [atx_n atx_head atx_f0 atx_a0];
  split; [hba|]; split; [hba|]; split; [hba|]; split; [hba|]; split; [hba| hba].

Ltac fix_sb :=
  try (lazymatch goal with
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) =>
           change (le1 (Z_to_bv 64 z)) with [Z_to_bv 8 z]; mem_after_store
       end).

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.

Local Definition zidle (P : Prop) : Prop := P.
Local Ltac zidle1 H := let T := type of H in change (zidle T) in H.
Local Ltac zidle_nsp H A sp := lazymatch A with context [bv_unsigned sp] => fail | _ => zidle1 H end.
Local Ltac zidle_begin sp n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(bv_unsigned sp - n, bv_unsigned sp)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : ro_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u32arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u64arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : bytes_at segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8ro segs m ?A _ |- _ => zidle_nsp H A sp
    end
  end.
Local Ltac zidle_end MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of MUz with munch _ ?m _ =>
      try unfold zidle in *; transport_after_call segs m mm MUz WMz; clear MUz WMz end end.

Local Ltac zidle_end_m m :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch goal with MU : munch _ m mm, WM : wmono _ m mm |- _ =>
      unfold zidle in *; transport_after_call usegs m mm MU WM end end.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Lemma swrap32_id : forall z, 0 <= z < 2^31 -> bv_swrap 32 z = z.
Proof.
  intros z Hz. unfold bv_swrap. rewrite bv_wrap_small; [lia|].
  unfold bv_half_modulus, bv_modulus. change (2 ^ Z.of_N (32 - 1)%N) with (2^31). change (2 ^ Z.of_N 32) with (2^32). lia.
Qed.

Lemma wz_eqb0 : forall z, 0 <= z < 2^64 -> bv_eqb (Z_to_bv 64 z) (Z_to_bv 64 0) = true -> z = 0.
Proof.
  intros z Hz H. apply bv_eqb_eq in H. apply (f_equal bv_unsigned) in H. rewrite !unsigned_lit in H by lia. exact H.
Qed.

Lemma Forall_skipn {A} (P : A -> Prop) : forall n (l : list A), Forall P l -> Forall P (skipn n l).
Proof. induction n as [|n IH]; intros [|x l] H; cbn; auto. inversion H; subst. apply IH. assumption. Qed.

Section TR.

  Variables (ra sp gp tp : word) (S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 : word).
  Variables (s : PState) (LB : list block) (p : bptr) (A cap L : Z) (content : list Z) (B lo : Z).
  Notation usp := (bv_unsigned sp).
  Hypothesis INB : In (p, A, cap) LB.
  Hypothesis CR : Forall (fun c => 0 <= c < 256) content.
  Hypothesis LEN1 : zlength content <= cap.
  Hypothesis CAP : cap <= 2^26.
  Hypothesis L0 : 0 <= L.
  Hypothesis L6 : 6 + L <= zlength content.
  Hypothesis SPB : usp <= B.
  Hypothesis B63 : B < 2^63.
  Hypothesis LOC : alloc_ceiling <= lo.
  Hypothesis LOG : GLOBALS_TOP <= lo.
  Hypothesis LOSP : lo <= usp - RTARGET_RUN_STACK.
  Hypothesis TP : tp = wz RATP.
  Hypothesis SP16 : usp mod 16 = 0.

  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis FREE : rfree_stmt.
  Hypothesis FREE0 : rfree_null_stmt.
  Hypothesis FUZZ : rfuzz_oneC_stmt.
  Hypothesis EMIT : @emit_printf_stmt PState ps_so set_so_ps.
  Hypothesis FWXO : fwritex_stdout_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBD : RHEAP_blocks_disjoint_stmt.

  Variable m0 : mem.

  Definition plen : Z := zlength content - 6 - L.
  Definition PAY : Z := A + 6 + L.
  Definition payload : list Z := skipn (Z.to_nat (6 + L)) content.
  Definition cfg : Z := if 0 <? L then znth content 2 else 0.
  Definition calls : Z := Z.land cfg 3 + 1.

  Lemma facts : 0 <= plen /\ plen + 6 <= 2^26 /\ zlength payload = plen /\ 0 <= cfg < 256 /\ 1 <= calls <= 4.
  Proof.
    unfold calls, cfg, plen, payload, zlength. rewrite length_skipn.
    assert (Hc : 0 <= (if 0 <? L then znth content 2 else 0) < 256).
    { destruct (0 <? L); [| lia]. pose proof (znth_range content 2 ltac:(unfold zlength in *; lia)) as Hin.
      exact (proj1 (Forall_forall _ _) CR _ Hin). }
    assert (0 <= Z.land (if 0 <? L then znth content 2 else 0) 3 <= 3).
    { set (c := if 0 <? L then znth content 2 else 0) in *. split; [apply Z.land_nonneg; lia|].
      replace (Z.land c 3) with (c mod 2^2) by (rewrite <- Z.land_ones by lia; reflexivity). pose proof (Z.mod_pos_bound c (2^2)); lia. }
    unfold zlength in *. lia.
  Qed.

  Definition FRAME (mm : mem) (j0 : list byte) : Prop :=
    rw_cells usegs mm (usp + -80) [CB 8 j0; C8 S7; C8 S6; C8 S5; C8 S4; C8 S3; C8 S2; C8 S1; C8 S0; C8 ra].

  Definition PRE_W : list (Z * Z) := [(usp - 128, usp); ((symaddr Symbols.Ubsan.s_target_run_initialized), (symaddr (Symbols.Ubsan.Sec.s_bss + 0x10051)%Z)); ((symaddr Symbols.Ubsan.s_slot), (symaddr (Symbols.Ubsan.s_builtin + 0x10)%Z)); ((symaddr (Symbols.Ubsan.s_builtin + 0x108)%Z), (symaddr (Symbols.Ubsan.s_builtin + 0x110)%Z))].

  Lemma tr_pre : forall (Q : machine_state -> Prop) t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : mem) (k : atx_state)
      (cdt thr sec : byte) (tm1 : word),
    stk usegs m lo usp -> mem_inv usegs m ->
    adp_cells k m -> rw_cells usegs m RGOT_LLVMINIT [C8 (wz 0)] ->
    rw_cells usegs m RLIBC_HEAD [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
    (forall (m' : mem) (j0 : list byte) (x1' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
        FRAME m' j0 -> stk usegs m' lo (usp + -80) ->
        munch PRE_W m m' -> wmono usegs m m' -> mem_inv usegs m' ->
        adp_cells ATX1 m' -> rw_cells usegs m' RGOT_LLVMINIT [C8 (wz 0)] ->
        rw_cells usegs m' RLIBC_HEAD [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
        evt usegs Q (MS (mkR x1' (wz (usp + -80)) gp tp t0' t1' t2' (wz plen) (wz PAY) a0' a1' a2' a3' a4' a5' a6' a7'
                              (wz L) (wz (A + 2)) (wz RINIT_FLAG) S5 S6 S7 S8 S9 S10 S11 t3' t4' t5' t6')
                        F (wz (symaddr (Symbols.Ubsan.s_target_run + 0x48)%Z)) fc None m' (seg_rom usegs))) ->
    evt usegs Q (MS (mkR ra sp gp tp t0 t1 t2 S0 S1 (wz (A + 2)) (wz L) (wz PAY) (wz plen) a4 a5 a6 a7 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
                    F (wz (symaddr Symbols.Ubsan.s_target_run)) fc None m (seg_rom usegs)).
  Proof.
    intros until tm1. intros ST MI ADP GOT LIBC K. pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    unfold RTARGET_RUN_STACK, LX_FUZZ_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in *.
    destruct ADP as (AL & ACB & AFIN & ALCK & AHD & AA0).
    unfold FRAME, PRE_W, RINIT_FLAG, RIN_CB, RATX_FIN, RATX_LOCK, RATX_HEAD, RATX_A0, RGOT_LLVMINIT, RLIBC_HEAD in *. cbv beta delta [MallocRep.wz] in *.
    pose proof (munch_refl [(usp - 128, usp); ((symaddr Symbols.Ubsan.s_target_run_initialized), (symaddr (Symbols.Ubsan.Sec.s_bss + 0x10051)%Z)); ((symaddr Symbols.Ubsan.s_slot), (symaddr (Symbols.Ubsan.s_builtin + 0x10)%Z)); ((symaddr (Symbols.Ubsan.s_builtin + 0x108)%Z), (symaddr (Symbols.Ubsan.s_builtin + 0x110)%Z))] m) as MU. pose proof (wmono_refl usegs m) as WM.
    destruct k; cbn [atx_n atx_head atx_f0 atx_a0] in *; unfold RATX_BUILTIN, R_CALL, R_AEF_GUARD in *.
    -
      zstep. carve_frame 80%nat ST.
      zidle_begin sp 80%Z MUz WMz.
      do 9 zstep.
      zidle_end MUz WMz.
      do 7 zstep.
      zstep. if_cases Hc; [| exfalso; revert Hc; vm_compute; congruence].

      zstep. zstep; fix_sb. zstep. zstep.
      zstep.
      call_sp (atexit_spec);
        [ exact ST | exact AFIN | exact ALCK | exact AHD | exact AA0 | exact LIBC | exact MI | lia | unfold GLOBALS_TOP; lia | ].
      lazymatch goal with H : stk _ _ _ _ |- _ => rename H into ST end.
      unfold RATX_FIN, RATX_LOCK, RATX_HEAD, RATX_A0, RATX_BUILTIN, R_CALL, RLIBC_HEAD in *.

      zstep. if_cases Ha; [| exfalso; revert Ha; vm_compute; congruence].
      zstep. zstep. zstep. if_cases Hg; [| exfalso; revert Hg; vm_compute; congruence].
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => eapply (K mx) end;
        first [ eassumption | adp_by_hyps ].
    -
      zstep. carve_frame 80%nat ST.
      zidle_begin sp 80%Z MUz WMz.
      do 9 zstep.
      zidle_end MUz WMz.
      do 7 zstep.
      zstep. if_cases Hc; [exfalso; revert Hc; vm_compute; congruence |].
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => eapply (K mx) end;
        first [ eassumption | adp_by_hyps ].
  Qed.

  Lemma tr_mid : forall (Q : machine_state -> Prop) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : mem) (j0 : list byte),
    FRAME m j0 -> mem_inv usegs m -> bytes_at usegs m A (to_bytes content) ->
    (forall a0' a1' : word, plen <> 0 ->
     evt usegs Q (MS (mkR (wz (symaddr (Symbols.Ubsan.s_target_run + 0x64)%Z)) (wz (usp + -80)) gp tp t0 t1 t2 (wz plen) (wz PAY) (wz plen) a1' a2 a3 a4 a5 a6 a7
                           (wz L) (wz (A + 2)) (wz RINIT_FLAG) (wz calls) S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
                     F (wz RMALLOC_SYM) fc None m (seg_rom usegs))) ->
    (forall a0' a1' : word, plen = 0 ->
     evt usegs Q (MS (mkR x1 (wz (usp + -80)) gp tp t0 t1 t2 (wz plen) (wz REMPTY) a0' a1' a2 a3 a4 a5 a6 a7
                           (wz 0) (wz (A + 2)) (wz RINIT_FLAG) (wz calls) S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
                     F (wz (symaddr (Symbols.Ubsan.s_target_run + 0xb0)%Z)) fc None m (seg_rom usegs))) ->
    evt usegs Q (MS (mkR x1 (wz (usp + -80)) gp tp t0 t1 t2 (wz plen) (wz PAY) a0 a1 a2 a3 a4 a5 a6 a7
                          (wz L) (wz (A + 2)) (wz RINIT_FLAG) S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
                    F (wz (symaddr (Symbols.Ubsan.s_target_run + 0x48)%Z)) fc None m (seg_rom usegs)).
  Proof.
    intros until j0. intros FR MI CT K1 K0. pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof facts as (F1 & F2 & F3 & F4 & F5).
    unfold FRAME, RINIT_FLAG, REMPTY, LX_EMPTY, RMALLOC_SYM in *. cbv beta delta [MallocRep.wz] in *.
    assert (RD : ov_read_bytes usegs m (wa (A + 2)) 1 = Some [Z_to_bv 8 (znth content 2)]).
    { eapply (bytes_at_read1 m A (to_bytes content) 2); [exact CT| lia| apply to_bytes_nth; apply znth_nth_error; lia| reflexivity]. }
    assert (HC3 : 0 <= Z.land cfg 3 <= 3).
    { split; [apply Z.land_nonneg; lia|]. replace (Z.land cfg 3) with (cfg mod 2^2) by (rewrite <- Z.land_ones by lia; reflexivity).
      pose proof (Z.mod_pos_bound cfg (2^2)); lia. }
    zstep. if_cases HL; zify_cond HL.
    -
      assert (EC : calls = 1) by (unfold calls, cfg; replace (0 <? L) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      rewrite EC in K1, K0.
      zstep. zstep. if_cases HP; zify_cond HP.
      +   do 2 zstep. apply (K1 a0 a1). lia.
      + do 2 zstep. apply (K0 a0 a1). lia.
    -
      assert (EC : calls = Z.land (znth content 2) 3 + 1) by (unfold calls, cfg; replace (0 <? L) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      pose proof (proj1 (Forall_forall _ _) CR _ (znth_range content 2 ltac:(lia))) as C2. cbv beta in C2.
      do 3 zstep.
      replace (bv_unsigned (Z_to_bv 8 (znth content 2))) with (znth content 2) in * by (rewrite Z_to_bv_unsigned; symmetry; apply bv_wrap_small; change (bv_modulus 8) with 256; lia).
      rewrite <- EC. zstep. if_cases HP; zify_cond HP.
      + do 2 zstep. apply (K0 (Z_to_bv 64 (Z.land (znth content 2) 3)) a1). lia.
      + do 2 zstep. apply (K1 (Z_to_bv 64 (Z.land (znth content 2) 3)) a1). lia.
  Qed.

  Lemma ps_get_set : forall (x : PState) so, ps_so (set_so_ps so x) = so. Proof. intros [? ? ? ?] so; reflexivity. Qed.
  Lemma ps_set_set : forall (x : PState) so so', set_so_ps so' (set_so_ps so x) = set_so_ps so' x. Proof. intros [? ? ? ?] so so'; reflexivity. Qed.

  Lemma in_leak_mono : forall (LK1 LK X : list block) b, In b (X ++ LK ++ LB) -> In b (X ++ (LK1 ++ LK) ++ LB).
  Proof.
    intros LK1 LK X b H. apply in_app_or in H as [H|H]; [apply in_or_app; left; exact H|].
    apply in_or_app; right. apply in_app_or in H as [H|H]; apply in_or_app; [left; apply in_or_app; right; exact H| right; exact H].
  Qed.
  Lemma in_leak_tail : forall (LK X : list block) b, In b LB -> In b (X ++ LK ++ LB).
  Proof. intros LK X b H. apply in_or_app; right. apply in_or_app; right. exact H. Qed.
  Lemma leak_perm : forall (LK1 LK X : list block), Permutation (LK1 ++ X ++ LK ++ LB) (X ++ (LK1 ++ LK) ++ LB).
  Proof. intros LK1 LK X. rewrite <- (app_assoc LK1 LK LB). apply Permutation_app_swap_app. Qed.

  Definition TENV (LK X : list block) (D : Z) (st : PState) (m : mem) : Prop :=
    RHEAP st (X ++ LK ++ LB) m /\ lx_statics m /\ zl_statics m /\ stderr_wfile0 m
    /\ rauxv_ok m B /\ stk usegs m lo (usp + -80) /\ (exists errv : word, rw_cells usegs m (errno_addr tp) [C4 errv])
    /\ mem_inv usegs m /\ stdout_file m (ps_so st) /\ adp_cells ATX1 m
    /\ (exists j0, FRAME m j0) /\ rdrv_pres LB usp m0 m /\ payload_ok m (X ++ LK ++ LB) D payload.

  Definition OWNED (X : list block) (D owned : Z) (o : option bptr) : Prop :=
    match o with
    | None => X = [] /\ owned = 0
    | Some pb => X = [(pb, D, plen)] /\ owned = D
    end.

  Notation POST := (rtarget_run_post ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 s LB B lo m0).

  Lemma tenv_incb : forall LK X D st m m' (b : byte),
    munch [((symaddr Symbols.Ubsan.s_oft_in_callback), (symaddr (Symbols.Ubsan.Sec.s_bss + 0x10055)%Z))] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
    RHEAP st (X ++ LK ++ LB) m -> lx_statics m -> zl_statics m -> stderr_wfile0 m -> rauxv_ok m B ->
    stdout_file m (ps_so st) -> rdrv_pres LB usp m0 m -> payload_ok m (X ++ LK ++ LB) D payload ->
    RHEAP st (X ++ LK ++ LB) m' /\ lx_statics m' /\ zl_statics m' /\ stderr_wfile0 m' /\ rauxv_ok m' B
    /\ stdout_file m' (ps_so st) /\ rdrv_pres LB usp m0 m' /\ payload_ok m' (X ++ LK ++ LB) D payload.
  Proof.
    intros LK X D st m m' b MU WM MI' HP LXS ZLS SEW AUX SOF PRES POK.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    unfold RTARGET_RUN_STACK, LX_FUZZ_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
    pose proof (agree_on_of_munch _ _ _ MU WM) as AG.
    assert (OUT : forall a, (a < (symaddr Symbols.Ubsan.s_oft_in_callback) \/ (symaddr (Symbols.Ubsan.Sec.s_bss + 0x10055)%Z) <= a) -> outside [((symaddr Symbols.Ubsan.s_oft_in_callback), (symaddr (Symbols.Ubsan.Sec.s_bss + 0x10055)%Z))] a) by (intros a Ha; cbn; lia).
    split. { eapply HFRAME; [exact HP| exact MU| exact WM|]. constructor; [| constructor]. right; left. cbn [fst snd].
             unfold MgU.MallocP.RMallocRep.RLIBC, MgU.MallocP.RMallocRep.RCTX, MgU.MallocP.RMallocRep.RSSP_GUARD, MgU.MallocP.RMallocRep.RGOT_SSP. lia. }
    split. { eapply lx_statics_agree; [exact AG| | exact LXS]. intros a Ha. apply OUT. unfold lxs_addr, LX_GOT_STDERR, LX_STDERR_PTR in *. lia. }
    split. { eapply zl_statics_agree; [exact AG| | exact ZLS]. intros a Ha. apply OUT. unfold zls_addr, ZL_RELRO_LO, ZL_RELRO_HI, ZL_GOT_LO, ZL_GOT_HI, ZH_STATICS, ZL_MREPL in *. lia. }
    split. { eapply stderr_wfile0_agree; [exact AG| | exact SEW]. intros a Ha. apply OUT. unfold stderr_addr in *. lia. }
    split. { eapply rauxv_ok_agree; [exact AG| | | exact AUX]; intros a Ha; apply OUT; [lia|]. unfold RAUXV_CELL in *. lia. }
    split. { eapply stdout_file_agree; [exact AG| | exact SOF]. intros a Ha. apply OUT. unfold stdout_addr in *. lia. }
    split. { eapply rdrv_pres_trans; [exact PRES|]. intros a Ha [HX _]. apply AG; [exact Ha|]. apply OUT.
             unfold DRVW, LXW_ZH, LXW_STDERR, RINIT_FLAG, RATX_FIN in HX. cbn in HX. lia. }
    destruct POK as (PB & PF & PD & PD2 & PD3 & PIN). split; [| split; [exact PF| split; [exact PD| split; [exact PD2| split; [exact PD3| exact PIN]]]]].
    eapply bytes_at_agree; [exact AG| exact PB|]. intros a Ha. rewrite to_bytes_length in Ha.
    destruct PIN as [EP|(bk & Hb & Hr1 & Hr2)]; [rewrite EP in Ha; cbn in Ha; lia|].
    apply OUT. pose proof (HBR _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5). unfold zlength, OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.Malloc.MCEIL in *; try (pose proof alloc_ceiling_range as CEIL_RANGE__). lia.
  Qed.

  Lemma tr_tail : forall LK X D owned o st (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s3v s5v s7v : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    TENV LK X D st m -> OWNED X D owned o -> frm0 fc ->
    implM usegs (lib_free_opt raw_free o ;;; mret (if 0 =? 0 then 0 else 1)) st POST
      (MS (mkR x1 (wz (usp + -80)) gp tp t0 t1 t2 (wz plen) (wz D) a0 a1 a2 a3 a4 a5 a6 a7
               (wz owned) s3v (wz RINIT_FLAG) s5v (wz 0) s7v S8 S9 S10 S11 t3 t4 t5 t6)
          F (wz (symaddr (Symbols.Ubsan.s_target_run + 0xf0)%Z)) fc None m (seg_rom usegs)).
  Proof.
    intros until m. intros TE OW FRM. pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof facts as (F1 & F2 & F3 & F4 & F5).
    destruct TE as (HP & LXS & ZLS & SEW & AUX & ST & [errv ERR] & MI & SOF & ADP & [j0 FR] & PRES & POK).
    unfold RTARGET_RUN_STACK, LX_FUZZ_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in *.
    unfold FRAME, RINIT_FLAG in *. cbv beta delta [MallocRep.wz] in *.
    destruct o as [pb|]; cbn [OWNED] in OW; destruct OW as [-> ->]; cbn [lib_free_opt].
    -
      unfold implM. iprefix. do 2 zstep. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm st POST msx) end.
      eapply implM_bind.
      { unfold RFREE_SYM in FREE. eapply (FREE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m st ([(pb, D, plen)] ++ LK ++ LB) pb D plen lo B errv);
          [exact HP| left; reflexivity| exact AUX| rewrite unsigned_lit by lia; lia
          | rewrite unsigned_lit by lia; exact ST| exact LOC| rewrite unsigned_lit by lia; unfold RFREE_STACK; lia
          | exact ERR| exact MI| exact TP| reflexivity]. }
      cbv beta. intros [] st' ms' PO.
      destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & -> & MI2 & ST2 & ERR2 & AUX2 & HPR & EFA & ESO & HP2).
      rewrite !unsigned_lit in ST2 by lia. rewrite !unsigned_lit in HPR by lia.
      replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_target_run + 0xf8)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_target_run + 0xf8)%Z)) by (symmetry; rpc).
      rewrite (lb_remove_head pb D plen (LK ++ LB) (HND _ _ _ HP)) in HPR, HP2.
      pose proof (agree_of_heap_pres _ _ _ _ HPR) as AG.

      assert (FR2 : rw_cells usegs m2 (usp + -80) [CB 8 j0; C8 S7; C8 S6; C8 S5; C8 S4; C8 S3; C8 S2; C8 S1; C8 S0; C8 ra]).
      { eapply rw_cells_agree; [exact AG| exact FR| intros a Ha; left; cbn in Ha; lia]. }
      apply implM_ret. zstep. zstep. zstep. do 9 zstep. zstep. zstep.
      release_frame FR2 ST2 (bv_unsigned sp).
      apply evt_done. unfold rtarget_run_post, RINIT_FLAG. cbn [Z.eqb Z.ltb Z.b2z].
      exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F, fc, m2, errv.
      split; [reflexivity|]. split; [lia|]. split; [exact MI2|]. split; [exact FRM|]. split; [exact ST2|].
      split; [exact ERR2|]. split; [exact AUX2|]. split; [exists LK; exact HP2|].
      split; [eapply lx_statics_agree; [exact AG| | exact LXS]; intros a Ha; right; left; unfold lxs_addr, ralloc_static, MgU.MallocP.RMallocRep.RLIBC, MgU.MallocP.RMallocRep.RCTX, MgU.MallocP.RMallocRep.RERRNO, MgU.MallocP.RMallocRep.RSSP_GUARD, MgU.MallocP.RMallocRep.RGOT_SSP, LX_GOT_STDERR, LX_STDERR_PTR in *; lia|].
      split; [eapply zl_statics_agree; [exact AG| | exact ZLS]; intros a Ha; right; left; unfold zls_addr, ralloc_static, MgU.MallocP.RMallocRep.RLIBC, MgU.MallocP.RMallocRep.RCTX, MgU.MallocP.RMallocRep.RERRNO, MgU.MallocP.RMallocRep.RSSP_GUARD, MgU.MallocP.RMallocRep.RGOT_SSP, ZL_RELRO_LO, ZL_RELRO_HI, ZL_GOT_LO, ZL_GOT_HI, ZH_STATICS, ZL_MREPL in *; lia|].
      split; [apply stderr_wfile0_wfile; eapply stderr_wfile0_agree; [exact AG| | exact SEW]; intros a Ha; right; left; unfold stderr_addr, ralloc_static, MgU.MallocP.RMallocRep.RLIBC, MgU.MallocP.RMallocRep.RCTX, MgU.MallocP.RMallocRep.RERRNO, MgU.MallocP.RMallocRep.RSSP_GUARD, MgU.MallocP.RMallocRep.RGOT_SSP in *; lia|].
      split; [exact (RHEAP_ssp _ _ _ HP2)|].
      split; [rewrite ESO; eapply stdout_file_agree; [exact AG| | exact SOF]; intros a Ha; right; left; unfold stdout_addr, ralloc_static, MgU.MallocP.RMallocRep.RLIBC, MgU.MallocP.RMallocRep.RCTX, MgU.MallocP.RMallocRep.RERRNO, MgU.MallocP.RMallocRep.RSSP_GUARD, MgU.MallocP.RMallocRep.RGOT_SSP in *; lia|].
      split; [eapply adp_cells_agree; [exact AG| | exact ADP]; intros a Ha; right; left; unfold drv_addr, RINIT_FLAG, RATX_FIN, ralloc_static, MgU.MallocP.RMallocRep.RLIBC, MgU.MallocP.RMallocRep.RCTX, MgU.MallocP.RMallocRep.RERRNO, MgU.MallocP.RMallocRep.RSSP_GUARD, MgU.MallocP.RMallocRep.RGOT_SSP in *; lia|].
      eapply rdrv_pres_trans; [exact PRES|]. apply rdrv_pres_of_heap. eapply rheap_pres_weaken; [exact HPR| lia| intros bk Hbk; apply in_or_app; right; exact Hbk].
    -
      apply implM_ret_bind. apply implM_ret. do 2 zstep.
      eapply evt_cut; [apply FREE0; reflexivity|]. cbv beta. intros ms1 ->.
      replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_target_run + 0xf8)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_target_run + 0xf8)%Z)) by (symmetry; rpc).
      zstep. zstep. zstep. do 9 zstep. zstep. zstep.
      release_frame FR ST (bv_unsigned sp).
      apply evt_done. unfold rtarget_run_post, RINIT_FLAG. cbn [Z.eqb Z.ltb Z.b2z app] in HP |- *.
      exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m, errv.
      split; [reflexivity|]. split; [lia|]. split; [exact MI|]. split; [exact FRM|]. split; [exact ST|].
      split; [exact ERR|]. split; [exact AUX|]. split; [exists LK; exact HP|].
      split; [exact LXS|]. split; [exact ZLS|]. split; [apply stderr_wfile0_wfile; exact SEW|]. split; [exact (RHEAP_ssp _ _ _ HP)|].
      split; [exact SOF|]. split; [exact ADP|]. exact PRES.
  Qed.

  Lemma lx_pres_of_munch : forall LB' SP X W m m',
    munch W m m' -> wmono usegs m m' -> (forall a, lx_client LB' SP X a -> outside W a) -> lx_pres LB' SP X m m'.
  Proof. intros LB' SP X W m m' MU WM HW. eapply agree_on_mono; [exact (agree_on_of_munch _ _ _ MU WM)| exact HW]. Qed.

  Lemma payload_bytes : forall m, bytes_at usegs m A (to_bytes content) -> bytes_at usegs m PAY (to_bytes payload).
  Proof.
    intros m H. unfold PAY, payload, to_bytes in *. rewrite <- (firstn_skipn (Z.to_nat (6 + L)) content) in H.
    rewrite map_app in H. apply bytes_at_app in H as [_ H]. rewrite length_map, length_firstn in H.
    replace (A + Z.of_nat (Init.Nat.min (Z.to_nat (6 + L)) (length content))) with (A + 6 + L) in H by (unfold zlength in L6; lia). exact H.
  Qed.

(*         2026-11-03, minigzip twin: tr_loop, tr_main and rtarget_run_proof cut (                        ).
   minigzip's target_run jals to 0x16d48, not LX_FUZZ = 0x167f4; its proof is MgH/MgDrvTarget. *)
End TR.

End WithCeiling0.
