(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Drv_target.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 358 of its 659 lines of code are new or changed and 352 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/plain_halts_any_exit/GzD/DrvTargetGz.v of this fuzz target, with its module paths changed; 9 of its 665 lines of code are new or changed and 3 lines of the source are left out. *)
(* reloc-zl14g5 b61803f42ca4886a8936fc9de97f66e0 *)
                                                  

From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.MallocP Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZInst ZTarget ZApiL ZHarnessL ZApiC ZHarnessC ZInstC ZTargetC Target Driver Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_drep Layout Exit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P Require Import Printf_stdio_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Zlib_iface Driver_iface Drv_kit Exit_cb Zc_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require F_memcpy Drv_facts Drv_target.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioHarness HarnessPro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzEnv.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzD Require Import EmitM1 DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation psegs := Image.psegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.
Ltac rpc := apply ret_pc_even; [lia| reflexivity].

Ltac hba :=
  lazymatch goal with
  | |- rw_cells _ _ ?A _ => match goal with H : rw_cells _ _ A _ |- _ => exact H end
  | |- stk _ _ _ _ => match goal with H : stk _ _ _ _ |- _ => exact H end
  | |- mem_inv _ _ => match goal with H : mem_inv _ _ |- _ => exact H end
  end.

Ltac errlit H TP := rewrite TP in H; cbv delta [MallocRep.wz] in H; rewrite (unsigned_lit RMallocRep.RATP) in H by (unfold RMallocRep.RATP; lia); unfold RMallocRep.RATP in H; cbn [Z.add] in H.
Ltac errgoal TP := rewrite TP; cbv delta [MallocRep.wz]; rewrite (unsigned_lit RMallocRep.RATP) by (unfold RMallocRep.RATP; lia); unfold RMallocRep.RATP; cbn [Z.add].

Ltac fix_sb :=
  try (lazymatch goal with
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) =>
           change (le1 (Z_to_bv 64 z)) with [Z_to_bv 8 z]; mem_after_store
       end).

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_nia__].

(* ------------------------------------------------------------------------- *)
(* A model's results                                                         *)
(* ------------------------------------------------------------------------- *)

(** Every result [c] can give satisfies [P]. *)
Definition rets {St A} (P : A -> Prop) (c : @M St A) : Prop := forall s, tall (fun p => P (fst p)) (c s).

Lemma tall_true : forall {R} (t : itree node (exc R)), tall (fun _ => True) t.
Proof. induction t as [[|r]|n k IH|k IH]; cbn; auto. Qed.

Lemma rets_bind : forall {St A B} (P : B -> Prop) (m : @M St A) (k : A -> @M St B),
  (forall a, rets P (k a)) -> rets P (mbind m k).
Proof.
  intros St A B P m k H s. unfold mbind. eapply tall_ebind; [apply tall_true|]. intros [a s'] _. apply H.
Qed.

Lemma rets_ret : forall {St A} (P : A -> Prop) (a : A), P a -> rets (St := St) P (mret a).
Proof. intros St A P a H s. exact H. Qed.

Lemma implM_rets : forall {St A} (c : @M St A) s (P : A -> Prop) Q ms,
  implM psegs c s Q ms -> rets P c -> implM psegs c s (fun r s' ms' => Q r s' ms' /\ P r) ms.
Proof.
  intros St A c s P Q ms H R. unfold implM in *.
  eapply impl_epost_mono; [eapply impl_tall; [exact H| apply R]|]. cbn. intros [a s'] ms' [HQ HP]. split; assumption.
Qed.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Section Gz.
Context {DS IS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.
Variable gfuel : nat.
Variable GZS : Z.
Hypothesis GZS0 : 0 <= GZS.

Local Notation gops := (ggops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end).

(** fuzz_one's result: 0 (also when mkstemp fails: patch 05), or -1 after a [goto exit]. *)
Lemma rets_fuzz_one : forall d, rets (fun r => r = 0 \/ r = -1) (fuzz_one_p gops ghops gfuel d).
Proof.
  intros d. unfold fuzz_one_p, fuzz_rest_p. cbn [gbind gret ggops gzops ghops hzops h_vla_open h_vla_close].
  apply rets_bind. intros [fd|e]; cbv beta iota; [| apply rets_ret; left; reflexivity].
  apply rets_bind. intros _. cbv zeta.
  apply rets_bind. intros mcell. apply rets_bind. intros file. apply rets_bind. intros [file' stop].
  apply rets_bind. intros _. apply rets_bind. intros _. apply rets_bind. intros _.
  apply rets_ret. destruct stop; [right| left]; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* What the harness's frame keeps of the driver                              *)
(* ------------------------------------------------------------------------- *)

(** The driver's bytes a harness call keeps: its frame and above, its blocks, its statics (the writable window
    but mallocng's and libc's cells, of which RELRO is untouched on both sides). *)
Definition hkept (LBc : list block) (spz a : Z) : Prop :=
  spz <= a \/ in_block LBc a \/ (0x2d000 <= a < 0x60000 /\ ~ ralloc_static a).

Lemma harness_agree : forall c s s' m m' sp O tp lo O' tp' lo',
  gframe c s s' m m' sp [] -> genv c s m O sp tp lo -> genv c s' m' O' sp tp' lo' ->
  agree_on (hkept (cl_LB c) (bv_unsigned sp)) m m'.
Proof.
  intros c s s' m m' sp O tp lo O' tp' lo' (F & _) (_ & RC & _) (_ & RC' & _) a Ha Hk.
  destruct (Z_lt_le_dec a RELRO_LO) as [L1|L1]; [| destruct (Z_lt_le_dec a RELRO_HI) as [L2|L2]].
  1, 3: apply F; [exact Ha| | exact I];
        destruct Hk as [Hk|[Hk|[Hw Hr]]]; [left; exact Hk| right; left; exact Hk| right; right];
        unfold gstatic, ralloc_static in *; unfold RELRO_LO, RELRO_HI, RMallocRep.RLIBC, RMallocRep.RCTX,
          RMallocRep.RERRNO, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP in *; lia.
  assert (E1 : m (wa a) = None) by (apply RC; rewrite wa_unsigned by lia; lia).
  assert (E2 : m' (wa a) = None) by (apply RC'; rewrite wa_unsigned by lia; lia).
  split; [congruence|]. unfold wview. rewrite E1, E2. exact (fun H => H).
Qed.

(** RELRO is [zl_statics]' first two ranges. *)
Lemma relro_of_zl : forall m, zl_statics m -> relro_clean m.
Proof.
  intros m (N1 & N2 & _) a Ha. unfold RELRO_LO, RELRO_HI in Ha.
  destruct (Z_lt_le_dec (bv_unsigned a) ZL_GOT_LO) as [L|L];
    [apply N1; unfold ZL_RELRO_LO, ZL_RELRO_HI, ZL_GOT_LO in *; lia| apply N2; unfold ZL_GOT_LO, ZL_GOT_HI in *; lia].
Qed.

(** [zl_statics] after a call that keeps RELRO clean and [__malloc_replaced]. *)
Lemma zl_statics_relro : forall P m m', relro_clean m' -> agree_on P m m' ->
  (forall a, ZL_MREPL <= a < ZL_MREPL + 4 -> P a) -> zl_statics m -> zl_statics m'.
Proof.
  intros P m m' RC AG HP (_ & _ & MR). unfold zl_statics.
  split; [intros a Ha; apply RC; unfold RELRO_LO, ZL_RELRO_LO, ZL_RELRO_HI, RELRO_HI in *; lia|].
  split; [intros a Ha; apply RC; unfold RELRO_LO, ZL_GOT_LO, ZL_GOT_HI, RELRO_HI in *; lia|].
  eapply rw_cells_agree; [exact AG| exact MR|]. intros a Ha. apply HP. cbn in Ha. lia.
Qed.

(** The adapter's two lines. *)
Lemma emit_model_0 : emit_model (dec_line 0) = stdout_vprintf ps_so set_so_ps pieces_emit_0.
Proof.
  unfold emit_model. replace (dec_line 0) with [48; 10] by (vm_compute; reflexivity).
  destruct (list_eq_dec Z.eq_dec [48; 10] [48; 10]) as [_|H]; [reflexivity| exfalso; apply H; reflexivity].
Qed.

Lemma emit_model_m1 : emit_model (dec_line (-1)) = stdout_vprintf ps_so set_so_ps pieces_emit_m1.
Proof.
  unfold emit_model. replace (dec_line (-1)) with [45; 49; 10] by (vm_compute; reflexivity).
  destruct (list_eq_dec Z.eq_dec [45; 49; 10] [48; 10]) as [H|_]; [discriminate H|].
  destruct (list_eq_dec Z.eq_dec [45; 49; 10] [45; 49; 10]) as [_|H]; [reflexivity| exfalso; apply H; reflexivity].
Qed.

(* ------------------------------------------------------------------------- *)
(* target_run                                                                *)
(* ------------------------------------------------------------------------- *)

Section TR.
  Variables (ra sp gp tp : word) (S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 : word).
  Variables (st0 : GSt) (LB : list block) (p : bptr) (A cap L : Z) (content : list Z) (B lo : Z).
  Notation usp := (bv_unsigned sp).
  Hypothesis INB : In (p, A, cap) LB.
  Hypothesis CR : Forall (fun c => 0 <= c < 256) content.
  Hypothesis LEN1 : zlength content <= cap.
  Hypothesis CAP : cap <= 2^26.
  Hypothesis L0 : 0 <= L.
  Hypothesis L6 : 6 + L <= zlength content.
  Hypothesis SPB : usp <= B.
  Hypothesis B62 : B < 2^62.
  Hypothesis LOC : alloc_ceiling <= lo.
  Hypothesis LOG : GLOBALS_TOP <= lo.
  Hypothesis LOSPG : lo <= usp - RTARGET_RUN_STACK_GZ GZS.
  Hypothesis TP : tp = wz RATP.
  Hypothesis SP16 : usp mod 16 = 0.
  Hypothesis SP47 : usp <= 2 ^ 47.

  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis FREE : rfree_stmt.
  Hypothesis FREE0 : rfree_null_stmt.
  Hypothesis FUZZ : fuzz_one_gz_stmt strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                      i_reset i_end gfuel GZS.
  Hypothesis EMIT : @emit_printf_stmt PState ps_so set_so_ps.
  Hypothesis EMIT_M1 : @emit_printf_m1_stmt PState ps_so set_so_ps.
  Hypothesis FWXO : fwritex_stdout_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBD : RHEAP_blocks_disjoint_stmt.

  Variable m0 : mem.

  Lemma LOSP : lo <= usp - RTARGET_RUN_STACK.
  Proof. unfold RTARGET_RUN_STACK_GZ in LOSPG. unfold RTARGET_RUN_STACK, LX_FUZZ_STACK, ZH_TEST_STACK, LX_PRINTF_STACK. lia. Qed.

  Local Notation plen := (Drv_target.plen L content).
  Local Notation PAY := (Drv_target.PAY A L).
  Local Notation payload := (Drv_target.payload L content).
  Local Notation cfg := (Drv_target.cfg L content).
  Local Notation calls := (Drv_target.calls L content).
  Local Notation FRAME := (Drv_target.FRAME ra sp S0 S1 S2 S3 S4 S5 S6 S7).
  Local Notation TENV := (Drv_target.TENV ra sp tp S0 S1 S2 S3 S4 S5 S6 S7 LB L content B lo m0).
  Local Notation POST := (rtarget_run_gz_post ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 st0 LB B lo m0).

  Lemma facts : 0 <= plen /\ plen + 6 <= 2^26 /\ zlength payload = plen /\ 0 <= cfg < 256 /\ 1 <= calls <= 4.
  Proof. exact (Drv_target.facts sp cap L content CR LEN1 CAP L0 L6). Qed.

  (** The payload copy, as the model holds it: none for an empty payload, else the block at [D]. *)
  Definition OWNEDG (X : list block) (D owned : Z) (o : option gptr) : Prop :=
    match o with
    | None => X = [] /\ owned = 0 /\ D = REMPTY
    | Some (pb, a) => X = [(pb, D, plen)] /\ owned = D /\ a = D
    end.

  Lemma tr_tail_gz : forall LK X D owned o (st : GSt) (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s3v s5v s7v : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem),
    TENV LK X D (gs_p st) m -> OWNEDG X D owned o -> frm0 fc ->
    implM psegs (mbind (g_free o) (fun _ => mret (if false then 78 else 0))) st POST
      (MS (mkR x1 (wz (usp + -80)) gp tp t0 t1 t2 (wz plen) (wz D) a0 a1 a2 a3 a4 a5 a6 a7
               (wz owned) s3v (wz RINIT_FLAG) s5v (wz 0) s7v S8 S9 S10 S11 t3 t4 t5 t6)
          F (wz 0x167e4) fc None m (seg_rom psegs)).
  Proof.
    intros until m. intros TE OW FRM. pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof facts as (F1 & F2 & F3 & F4 & F5). pose proof LOSP as LOSP'.
    destruct TE as (HP & LXS & ZLS & SEW & AUX & ST & [errv ERR] & MI & SOF & ADP & [j0 FR] & PRES & POK).
    unfold RTARGET_RUN_STACK, LX_FUZZ_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in *.
    unfold Drv_target.FRAME, RINIT_FLAG in *. cbv beta delta [MallocRep.wz] in *.
    destruct o as [[pb a]|]; cbn [OWNEDG] in OW; [destruct OW as (-> & -> & ->)| destruct OW as (-> & -> & _)]; cbn [g_free].
    -
      unfold implM. iprefix. do 2 zstep. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm st POST msx) end.
      eapply implM_bind.
      { apply implM_lift_keep. unfold RFREE_SYM in FREE.
        eapply (FREE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m (gs_p st) ([(pb, D, plen)] ++ LK ++ LB) pb D plen lo B errv);
          [exact HP| left; reflexivity| exact AUX| rewrite unsigned_lit by lia; lia
          | rewrite unsigned_lit by lia; exact ST| exact LOC| rewrite unsigned_lit by lia; unfold RFREE_STACK; lia
          | exact ERR| exact MI| exact TP| reflexivity]. }
      cbv beta. intros [] st' ms' [PO _].
      destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & -> & MI2 & ST2 & ERR2 & AUX2 & HPR & EFA & ESO & HP2).
      rewrite !unsigned_lit in ST2 by lia. rewrite !unsigned_lit in HPR by lia.
      replace (ret_pc (Z_to_bv 64 0x167ec)) with (Z_to_bv 64 0x167ec) by (symmetry; rpc).
      rewrite (lb_remove_head pb D plen (LK ++ LB) (HND _ _ _ HP)) in HPR, HP2.
      pose proof (agree_of_heap_pres _ _ _ _ HPR) as AG.
      assert (FR2 : rw_cells psegs m2 (usp + -80) [CB 8 j0; C8 S7; C8 S6; C8 S5; C8 S4; C8 S3; C8 S2; C8 S1; C8 S0; C8 ra]).
      { eapply rw_cells_agree; [exact AG| exact FR| intros x Hx; left; cbn in Hx; lia]. }
      apply implM_ret. zstep. zstep. zstep. do 9 zstep. zstep. zstep.
      release_frame FR2 ST2 (bv_unsigned sp).
      apply evt_done. unfold rtarget_run_gz_post, RINIT_FLAG. cbn [Z.eqb Z.ltb Z.b2z].
      exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F, fc, m2, errv.
      split; [reflexivity|]. split; [lia|]. split; [exact MI2|]. split; [exact FRM|]. split; [exact ST2|].
      split; [exact ERR2|]. split; [exact AUX2|]. split; [exists LK; exact HP2|].
      split; [eapply lx_statics_agree; [exact AG| | exact LXS]; intros x Hx; right; left; unfold lxs_addr, ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP, LX_GOT_STDERR, LX_STDERR_PTR in *; lia|].
      split; [eapply zl_statics_agree; [exact AG| | exact ZLS]; intros x Hx; right; left; unfold zls_addr, ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP, ZL_RELRO_LO, ZL_RELRO_HI, ZL_GOT_LO, ZL_GOT_HI, ZH_STATICS, ZL_MREPL in *; lia|].
      split; [apply stderr_wfile0_wfile; eapply stderr_wfile0_agree; [exact AG| | exact SEW]; intros x Hx; right; left; unfold stderr_addr, ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP in *; lia|].
      split; [exact (RHEAP_ssp _ _ _ HP2)|].
      split; [rewrite ESO; eapply stdout_file_agree; [exact AG| | exact SOF]; intros x Hx; right; left; unfold stdout_addr, ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP in *; lia|].
      split; [eapply adp_cells_agree; [exact AG| | exact ADP]; intros x Hx; right; left; unfold drv_addr, RINIT_FLAG, RATX_FIN, ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP in *; lia|].
      eapply rdrv_pres_trans; [exact PRES|]. apply rdrv_pres_of_heap. eapply rheap_pres_weaken; [exact HPR| lia| intros bk Hbk; apply in_or_app; right; exact Hbk].
    -
      apply implM_retb. apply implM_ret. do 2 zstep.
      eapply evt_cut; [apply FREE0; reflexivity|]. cbv beta. intros ms1 ->.
      replace (ret_pc (Z_to_bv 64 0x167ec)) with (Z_to_bv 64 0x167ec) by (symmetry; rpc).
      zstep. zstep. zstep. do 9 zstep. zstep. zstep.
      release_frame FR ST (bv_unsigned sp).
      apply evt_done. unfold rtarget_run_gz_post, RINIT_FLAG. cbn [Z.eqb Z.ltb Z.b2z app] in HP |- *.
      exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m, errv.
      split; [reflexivity|]. split; [lia|]. split; [exact MI|]. split; [exact FRM|]. split; [exact ST|].
      split; [exact ERR|]. split; [exact AUX|]. split; [exists LK; exact HP|].
      split; [exact LXS|]. split; [exact ZLS|]. split; [apply stderr_wfile0_wfile; exact SEW|]. split; [exact (RHEAP_ssp _ _ _ HP)|].
      split; [exact SOF|]. split; [exact ADP|]. exact PRES.
  Qed.

  (** The harness call's payload: the driver's own memory, below [lo]. *)
  Lemma payload_call : forall LK X D owned o (st : GSt) m spw,
    OWNEDG X D owned o -> payload_ok m (X ++ LK ++ LB) D payload ->
    genv (mkGCl (X ++ LK ++ LB) B) st m [] spw tp lo ->
    gclient (mkGCl (X ++ LK ++ LB) B) st spw D (zlen payload) /\ D + zlen payload <= lo.
  Proof.
    intros LK X D owned o st m spw OW (PB & PF & PD & PD2 & PD3 & PIN) E.
    pose proof facts as (_ & _ & F3 & _).
    destruct o as [[pb a]|]; cbn [OWNEDG] in OW.
    - destruct OW as (-> & -> & ->).
      pose proof (genv_block _ _ _ _ _ _ _ (pb, D, plen) E ltac:(cbn [oblocks map app cl_LB]; left; reflexivity))
        as (_ & _ & K & _).
      cbn [blk_addr blk_size fst snd] in K.
      change (zlen payload) with (zlength payload). rewrite F3.
      split; [right; left; exists (pb, D, plen); split; [left; reflexivity| cbn [blk_addr blk_size fst snd]; lia]| lia].
    - destruct OW as (-> & -> & ->). cbn [app] in *.
      destruct PIN as [EP | (b & Hb & Hr1 & Hr2)].
      + rewrite EP. change (zlen (@nil Z)) with 0. unfold REMPTY, LX_EMPTY.
        split; [right; right; unfold gstatic; unfold RELRO_LO, RELRO_HI, RMallocRep.RLIBC, RMallocRep.RCTX,
                RMallocRep.RERRNO, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP; lia| unfold GLOBALS_TOP in LOG; lia].
      + pose proof (genv_block _ _ _ _ _ _ _ b E ltac:(cbn [oblocks map app cl_LB]; exact Hb)) as (_ & _ & K & _).
        change (zlen payload) with (zlength payload).
        split; [right; left; exists b; split; [exact Hb| lia]| lia].
  Qed.

  (** A kept byte of the driver's: its frame and above, its blocks, its statics. *)
  Ltac hk := first [ left; lia
                   | right; left; eexists; split; [apply in_or_app; right; apply in_or_app; right; eassumption| lia]
                   | right; right; unfold ralloc_static; unfold RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO,
                       RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP; lia ].

  Lemma tr_loop_gz : forall (k : nat) LK X D owned o (st : GSt)
      (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s3v : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    (1 <= k)%nat -> Z.of_nat k <= 4 ->
    TENV LK X D (gs_p st) m -> OWNEDG X D owned o -> frm0 fc -> xcb_cells m -> gfd_ok st ->
    implM psegs (mbind (run_calls_p gops ghops gfuel payload k false)
                       (fun bad => mbind (g_free o) (fun _ => mret (if bad then 78 else 0)))) st POST
      (MS (mkR x1 (wz (usp + -80)) gp tp t0 t1 t2 (wz plen) (wz D) a0 a1 a2 a3 a4 a5 a6 a7
               (wz owned) s3v (wz RINIT_FLAG) (wz (Z.of_nat k)) (wz 0) (wz (-2)) S8 S9 S10 S11 t3 t4 t5 t6)
          F (wz 0x167ac) fc None m (seg_rom psegs)).
  Proof.
    induction k as [|k IH]; intros until m; intros K1 K4 TE OW FRM XC GFD; [lia|].
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof facts as (F1 & F2 & F3 & F4 & F5). pose proof LOSP as LOSP'.
    pose proof TE as TE0. destruct TE as (HP & LXS & ZLS & SEW & AUX & ST & [errv ERR] & MI & SOF & ADP & [j0 FR] & PRES & POK).
    destruct ADP as (AL & ACB & AFIN & ALCK & AHD & AA0). cbn [atx_n atx_head atx_f0 atx_a0] in AL, ALCK, AHD, AA0.
    unfold RTARGET_RUN_STACK, LX_FUZZ_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP', LOG.
    unfold RTARGET_RUN_STACK_GZ in LOSPG.
    unfold Drv_target.FRAME, RINIT_FLAG, RIN_CB, RATX_FIN, RATX_LOCK, RATX_HEAD, RATX_A0, RATX_BUILTIN, R_CALL, R_AEF_GUARD in FR, AL, ACB, AFIN, ALCK, AHD, AA0 |- *.
    cbv beta delta [MallocRep.wz] in TP |- *.
    cbn [run_calls_p]. cbn [gbind gret ggops gzops ghops hzops h_stdout].
    apply implM_bind_assoc.

    errlit ERR TP.
    unfold implM. iprefix.
    pose proof (munch_refl [(0x3e9d4, 0x3e9d5)] m) as MUa. pose proof (wmono_refl psegs m) as WMa.
    zstep. zstep; fix_sb.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?ma _) =>
      lazymatch goal with MIa : mem_inv _ ma |- _ =>
        destruct (Drv_target.tenv_incb sp LB L content B lo SPB LOG LOSP HFRAME HBR m0 LK X D (gs_p st) m ma (Z_to_bv 8 1)
                    MUa WMa MIa HP LXS ZLS SEW AUX SOF PRES POK)
          as (HPa & LXSa & ZLSa & SEWa & AUXa & SOFa & PRESa & POKa)
      end end.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?ma _) =>
      assert (XCa : xcb_cells ma) by (eapply xcb_cells_agree; [exact (agree_on_of_munch _ _ _ MUa WMa)| intros a Ha; cbn [outside]; unfold xcb_addr, REXIT_LOCK in Ha; lia| exact XC]) end.
    clear MUa WMa HP LXS ZLS SEW AUX SOF PRES POK.
    do 3 zstep. apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm st POST msx) end.
    lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?ma _) =>
      assert (ENV0 : genv (mkGCl (X ++ LK ++ LB) B) st ma [] (wz (usp + -80)) tp lo);
      [ unfold genv; cbn [oblocks map app cl_LB cl_B];
        split; [exact HPa|]; split; [exact (relro_of_zl _ ZLSa)|]; split; [exact AUXa|];
        split; [rewrite unsigned_lit by lia; lia|]; split; [exact B62|];
        split; [rewrite unsigned_lit by lia; hba|]; split; [rewrite unsigned_lit by lia; lia|];
        split; [exact LOC|]; split; [unfold GLOBALS_TOP; lia|];
        split; [exists errv; errgoal TP; hba|]; split; [exact TP| split; [hba| split; [exact GFD|]]];
        rewrite unsigned_lit by lia; lia
      | pose proof (payload_call LK X D owned o st ma (wz (usp + -80)) OW POKa ENV0) as (DCL & DLO) ]
    end.
    eapply implM_bind.
    { eapply implM_rets; [| apply rets_fuzz_one].
      lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?ma _) =>
      eapply (FUZZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc ma (mkGCl (X ++ LK ++ LB) B) st lo payload D);
        [ exact ENV0
        | rewrite unsigned_lit by lia; lia
        | rewrite unsigned_lit by lia; replace (usp + -80) with (usp - 80) by lia; rewrite Zminus_mod, SP16; reflexivity
        | exact FRM
        | reflexivity
        | change (zlen payload) with (zlength payload); rewrite F3; reflexivity
        | exact (proj1 POKa)
        | exact (proj1 (proj2 POKa))
        | exact DCL
        | exact (proj1 (proj2 (proj2 POKa)))
        | exact DLO
        | change (zlen payload) with (zlength payload); destruct POKa as (_ & _ & _ & _ & H30 & _); lia ]
      end. }
    cbv beta. intros rc st1 ms1 [PO RC].
    try match goal with mq : mem |- _ => lazymatch goal with _ : RHEAP (gs_p st) _ mq |- _ => rename mq into ma end end.
    unfold hpost, gz_post in PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1' & fc1 & m1 & -> & FRM1 & ENV1 & FRAME1 & _ & A0).
    pose proof (harness_agree _ _ _ _ _ _ _ _ _ _ _ _ FRAME1 ENV0 ENV1) as AG1.
    rewrite unsigned_lit in AG1 by lia. cbn [cl_LB] in AG1.
    destruct FRAME1 as (_ & ESO1 & _ & _).
    destruct ENV1 as (HP1 & RC1 & AUX1 & _ & _ & ST1 & _ & _ & _ & (errv1 & ERR1) & _ & MI1 & GFD1 & _).
    cbn [oblocks map app cl_LB cl_B] in HP1, AUX1.
    rewrite !unsigned_lit in ST1 by lia.
    replace (ret_pc (Z_to_bv 64 0x167c0)) with (Z_to_bv 64 0x167c0) by (symmetry; rpc).

    assert (FR1 : rw_cells psegs m1 (usp + -80) [CB 8 j0; C8 S7; C8 S6; C8 S5; C8 S4; C8 S3; C8 S2; C8 S1; C8 S0; C8 ra]).
    { eapply rw_cells_agree; [exact AG1| hba|]. intros a Ha. cbn in Ha. hk. }
    assert (LXS1 : lx_statics m1).
    { eapply lx_statics_agree; [exact AG1| | exact LXSa]. intros a Ha. unfold lxs_addr, LX_GOT_STDERR, LX_STDERR_PTR in Ha. hk. }
    assert (ZLS1 : zl_statics m1).
    { eapply zl_statics_agree; [exact AG1| | exact ZLSa]. intros a Ha.
      unfold zls_addr, ZL_RELRO_LO, ZL_RELRO_HI, ZL_GOT_LO, ZL_GOT_HI, ZH_STATICS, ZL_MREPL in Ha. hk. }
    assert (SEW1 : stderr_wfile0 m1).
    { eapply stderr_wfile0_agree; [exact AG1| | exact SEWa]. intros a Ha. unfold stderr_addr in Ha. hk. }
    assert (SOF1 : stdout_file m1 (ps_so (gs_p st1))).
    { rewrite ESO1. eapply stdout_file_agree; [exact AG1| | exact SOFa]. intros a Ha. unfold stdout_addr in Ha. hk. }
    Ltac tr_adp AG1 H := eapply rw_cells_agree; [exact AG1| exact H|]; intros a Ha; cbn in Ha; hk.
    assert (AL1 : rw_cells psegs m1 0x3e9d0 [C1 (Z_to_bv 8 1)]) by tr_adp AG1 AL.
    assert (ACB1 : rw_cells psegs m1 0x3e9d4 [C1 (Z_to_bv 8 1)]) by tr_adp AG1 ACB.
    assert (AFIN1 : rw_cells psegs m1 0x5eb10 [C1 (Z_to_bv 8 0)]) by tr_adp AG1 AFIN.
    assert (ALCK1 : rw_cells psegs m1 0x5eb14 [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 1)]) by tr_adp AG1 ALCK.
    assert (AHD1 : rw_cells psegs m1 0x5eb20 [C8 (Z_to_bv 64 0x5eb28); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0x243a8)]) by tr_adp AG1 AHD.
    assert (AA01 : rw_cells psegs m1 0x5ec30 [C8 (Z_to_bv 64 0x1684c)]) by tr_adp AG1 AA0.
    assert (XC1 : xcb_cells m1).
    { eapply xcb_cells_agree; [exact AG1| | exact XCa]. intros a Ha. unfold xcb_addr, REXIT_LOCK in Ha. hk. }
    assert (PRES1 : rdrv_pres LB usp m0 m1).
    { eapply rdrv_pres_trans; [exact PRESa|]. intros a Ha (HX & Hc).
      apply AG1; [exact Ha|]. destruct Hc as [Hc|[(b & Hb & Hr)|Hc]].
      - left. lia.
      - right; left. exists b. split; [apply in_or_app; right; apply in_or_app; right; exact Hb| exact Hr].
      - right; right. exact Hc. }
    assert (POK1 : payload_ok m1 (X ++ LK ++ LB) D payload).
    { destruct POKa as (PB & PF & PD & PD2 & PD3 & PIN). split; [| exact (conj PF (conj PD (conj PD2 (conj PD3 PIN))))].
      eapply bytes_at_agree; [exact AG1| exact PB|]. intros a Ha. rewrite to_bytes_length in Ha.
      destruct PIN as [EP|(b & Hb & Hr1 & Hr2)]; [rewrite EP in Ha; cbn in Ha; lia|].
      right; left. exists b. split; [exact Hb| unfold zlength in *; lia]. }
    clear AG1 FR AL ACB AFIN ALCK AHD AA0 HPa LXSa ZLSa SEWa AUXa SOFa PRESa POKa ERR XCa.
    errlit ERR1 TP.

    apply implM_bind_assoc.
    unfold implM. iprefix.
    pose proof (munch_refl [(0x3e9d4, 0x3e9d5)] m1) as MUb. pose proof (wmono_refl psegs m1) as WMb.
    zstep. zstep; fix_sb.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mb _) =>
      lazymatch goal with MIb : mem_inv _ mb |- _ =>
        destruct (Drv_target.tenv_incb sp LB L content B lo SPB LOG LOSP HFRAME HBR m0 LK X D (gs_p st1) m1 mb (Z_to_bv 8 0)
                    MUb WMb MIb HP1 LXS1 ZLS1 SEW1 AUX1 SOF1 PRES1 POK1)
          as (HPb & LXSb & ZLSb & SEWb & AUXb & SOFb & PRESb & POKb)
      end end.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mb _) =>
      assert (XCb : xcb_cells mb) by (eapply xcb_cells_agree; [exact (agree_on_of_munch _ _ _ MUb WMb)| intros a Ha; cbn [outside]; unfold xcb_addr, REXIT_LOCK in Ha; lia| exact XC1]) end.
    clear MUb WMb HP1 LXS1 ZLS1 SEW1 AUX1 SOF1 PRES1 POK1.
    zstep. zstep. apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm st1 POST msx) end.
    (* the line: "0\n" or "-1\n" *)
    assert (EMITA : forall (rc' : Z) (bb : word) (Fx : bvmap 5 word) (fcx : bv 32) (mx : mem) (stx : GSt)
                           (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 : word),
               rc' = 0 \/ rc' = -1 -> bb = gzw rc' ->
               stdout_file mx (ps_so (gs_p stx)) -> stk psegs mx lo (bv_unsigned (wz (usp + -80))) ->
               ssp_cells mx rr_guard -> mem_inv psegs mx -> frm0 fcx ->
               implM psegs (emit_model (dec_line rc')) (gs_p stx)
                 (fun r s' ms' => emit_printf_post ps_so (wz 0x167d0) (wz (usp + -80)) gp tp
                                    (wz plen) (wz D) (wz owned) bb (wz RINIT_FLAG) (wz (Z.of_nat (S k))) (wz 0) (wz (-2))
                                    S8 S9 S10 S11 Fx lo rr_guard mx r s' ms' /\ but_so s' = but_so (gs_p stx))
                 (MS (mkR (wz 0x167d0) (wz (usp + -80)) gp tp y0 y1 y2 (wz plen) (wz D) y3 bb y4 y5 y6 y7 y8 y9
                          (wz owned) bb (wz RINIT_FLAG) (wz (Z.of_nat (S k))) (wz 0) (wz (-2)) S8 S9 S10 S11 y10 y11 y12 y13)
                     Fx (wz 0x1687c) fcx None mx (seg_rom psegs))).
    { intros rc' bb Fx fcx mx stx y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 HR -> SOFx STx SSPx MIx FRMx.
      destruct HR as [-> | ->].
      - rewrite emit_model_0.
        eapply implM_keepsf; [| apply stdout_vprintf_keeps].
        eapply (EMIT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fx fcx mx (gs_p stx) lo rr_guard);
          [apply Drv_target.ps_get_set| apply Drv_target.ps_set_set| exact FWXO| exact SOFx| vm_compute; reflexivity
          | exact STx| rewrite unsigned_lit by lia; unfold EMIT_DEPTH; lia
          | unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P.Layout.GLOBALS_TOP,
              OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P.Layout.GLOBALS_TOP; lia  (* EMIT is PlainE0's Printf_stdio_iface *)
          | rewrite unsigned_lit by lia; lia| exact SSPx| exact MIx| exact FRMx].
      - rewrite emit_model_m1.
        eapply implM_keepsf; [| apply stdout_vprintf_keeps].
        eapply (EMIT_M1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fx fcx mx (gs_p stx) lo rr_guard);
          [apply Drv_target.ps_get_set| apply Drv_target.ps_set_set| exact FWXO| exact SOFx| vm_compute; reflexivity
          | exact STx| rewrite unsigned_lit by lia; unfold EMIT_DEPTH; lia
          | unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P.Layout.GLOBALS_TOP,
              OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P.Layout.GLOBALS_TOP; lia  (* EMIT is PlainE0's Printf_stdio_iface *)
          | rewrite unsigned_lit by lia; lia| exact SSPx| exact MIx| exact FRMx]. }
    eapply implM_bind.
    { unfold emit_out. apply implM_lift_keep.
      lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?mb _) =>
        eapply (EMITA rc b0 F1' fc1 mb st1); [exact RC| exact A0| exact SOFb| rewrite unsigned_lit by lia; hba
                                              | exact (RHEAP_ssp _ _ _ HPb)| hba| exact FRM1] end. }
    cbv beta. intros [] st2 ms2 [[PO EBS] [EFD2 EFS2]].
    pose proof (gfd_ok_same st1 st2 EFD2 EFS2 GFD1) as GFD2.
    try match goal with mq : mem |- _ => lazymatch goal with _ : RHEAP (gs_p st1) _ mq |- _ => rename mq into mb end end.
    destruct PO as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2' & fc2 & m2 & -> & MU2 & WM2 & MI2 & FRM2 & HF2 & ST2 & SOF2 & SSP2).
    rewrite !unsigned_lit in MU2 by lia. rewrite !unsigned_lit in ST2 by lia.
    replace (ret_pc (Z_to_bv 64 0x167d0)) with (Z_to_bv 64 0x167d0) by (symmetry; rpc).
    destruct (but_so_eq _ _ EBS) as (EM2 & EBRK2 & EFA2).
    pose proof (agree_on_of_munch _ _ _ MU2 WM2) as AG2.
    assert (OUT2 : forall a, (usp + -80 <= a \/ (0x2d000 <= a < 0x60000 /\ ~ stdout_addr a) \/ (a < lo /\ (a < 0x10000 \/ 0x60000 <= a))) ->
                             outside [(lo, usp + -80); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] a).
    { intros a Ha. unfold stdout_addr in Ha. cbn. unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in LOC; try (pose proof alloc_ceiling_range as CEIL_RANGE__). lia. }
    assert (XC2 : xcb_cells m2) by (eapply xcb_cells_agree; [exact AG2| intros a Ha; apply OUT2; right; left; unfold xcb_addr, REXIT_LOCK, stdout_addr in *; lia| exact XCb]).
    assert (TE2 : TENV LK X D (gs_p st2) m2).
    { unfold Drv_target.TENV, Drv_target.FRAME, adp_cells, RINIT_FLAG, RIN_CB, RATX_FIN, RATX_LOCK, RATX_HEAD, RATX_A0, RATX_BUILTIN, R_CALL, R_AEF_GUARD. cbn [atx_n atx_head atx_f0 atx_a0].
      split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]]]]]].
      - eapply RHEAP_ext; [| exact EM2| exact EBRK2].
        eapply HFRAME; [exact HPb| exact MU2| exact WM2|].
        constructor; [left; cbn [fst]; exact LOC|]. constructor; [| constructor; [| constructor]];
          right; left; cbn [fst snd]; unfold RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP; lia.
      - eapply lx_statics_agree; [exact AG2| | exact LXSb]. intros a Ha. apply OUT2. right; left.
        unfold lxs_addr, stdout_addr, LX_GOT_STDERR, LX_STDERR_PTR in *. lia.
      - eapply zl_statics_agree; [exact AG2| | exact ZLSb]. intros a Ha. apply OUT2. right; left. unfold zls_addr, stdout_addr, ZL_RELRO_LO, ZL_RELRO_HI, ZL_GOT_LO, ZL_GOT_HI, ZH_STATICS, ZL_MREPL in *. lia.
      - eapply stderr_wfile0_agree; [exact AG2| | exact SEWb]. intros a Ha. apply OUT2. right; left. unfold stderr_addr, stdout_addr in *. lia.
      - eapply rauxv_ok_agree; [exact AG2| | | exact AUXb]; intros a Ha; apply OUT2; [left; lia| right; left]. unfold RAUXV_CELL, stdout_addr in *. lia.
      - exact ST2.
      - exists errv1. errgoal TP. eapply rw_cells_agree; [exact AG2| hba|]. intros a Ha. apply OUT2. right; left. cbn in Ha. unfold stdout_addr. lia.
      - exact MI2.
      - exact SOF2.
      - repeat split; (eapply rw_cells_agree; [exact AG2| hba|]; intros a Ha; apply OUT2; right; left; cbn in Ha; unfold stdout_addr; lia).
      - exists j0. eapply rw_cells_agree; [exact AG2| hba|]. intros a Ha. apply OUT2. left. cbn in Ha. lia.
      - eapply rdrv_pres_trans; [exact PRESb|]. eapply Drv_target.lx_pres_of_munch; [exact MU2| exact WM2|].
        intros a [HX [Ha|[(b & Hb & Hr)|[Ha Hs]]]]; apply OUT2.
        + left. lia.
        + right; right. pose proof (HBR _ _ _ _ HPb (Drv_target.in_leak_tail LB _ _ _ Hb)) as (R1 & R2 & R3 & R4 & R5). unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in *; try (pose proof alloc_ceiling_range as CEIL_RANGE__). lia.
        + right; left. split; [exact Ha|]. intros Hso. apply HX. unfold stdout_addr in Hso. unfold DRVW. cbn. lia.
      - destruct POKb as (PB & PF & PD & PD2 & PD3 & PIN). split; [| split; [exact PF| split; [exact PD| split; [exact PD2| split; [exact PD3| exact PIN]]]]].
        eapply bytes_at_agree; [exact AG2| exact PB|]. intros a Ha. rewrite to_bytes_length in Ha.
        destruct PIN as [EP|(b & Hb & Hr1 & Hr2)]; [rewrite EP in Ha; cbn in Ha; lia|].
        apply OUT2. right; right. pose proof (HBR _ _ _ _ HPb Hb) as (R1 & R2 & R3 & R4 & R5). unfold zlength, OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in *; try (pose proof alloc_ceiling_range as CEIL_RANGE__). lia. }

    (* the result is 0 or -1: no bad-return flag *)
    destruct RC as [-> | ->]; cbn [orb negb Z.eqb]; subst b0; unfold gzw.
    all: unfold implM; iprefix.
    all: zstep; zstep; if_cases HB; [| exfalso; revert HB; vm_compute; congruence].
    all: zstep; rewrite (MallocRep.wz_unsigned (Z.of_nat (S k))) by lia;
         rewrite (Drv_target.swrap32_id (Z.of_nat (S k) + -1)) by lia; replace (Z.of_nat (S k) + -1) with (Z.of_nat k) by lia.
    all: zstep; if_cases HK; zify_cond HK.
    all: try (apply evt_done; apply (IH LK X D owned o st2); [lia| lia| exact TE2| exact OW| exact FRM2| exact XC2| exact GFD2]).
    all: apply evt_done; cbn [run_calls_p gbind gret ggops gzops]; apply implM_retb;
         replace k with 0%nat by lia; cbn [Z.of_nat];
         apply (tr_tail_gz LK X D owned o st2); [exact TE2| exact OW| exact FRM2].
  Qed.

  (** Reduce the model term only (beta / iota), never the machine state. *)
  Ltac mred := lazymatch goal with |- implM ?sg ?t ?s0 ?Q ?msx => let t' := eval cbv beta iota in t in change (implM sg t' s0 Q msx) end.
  Ltac cli_gz := right; left; unfold ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP.
  Ltac cl3_gz OUT3 := apply OUT3; left.

  Theorem tr_main_gz : forall (t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (errv : word),
    RHEAP (gs_p st0) LB m0 -> bytes_at psegs m0 A (to_bytes content) ->
    lx_statics m0 -> zl_statics m0 -> stderr_wfile0 m0 -> stdout_file m0 (ps_so (gs_p st0)) -> xcb_cells m0 ->
    rdrv_statics m0 -> rw_cells psegs m0 RGOT_LLVMINIT [C8 (wz 0)] ->
    rauxv_ok m0 B -> stk psegs m0 lo usp -> rw_cells psegs m0 (errno_addr tp) [C4 errv] -> mem_inv psegs m0 -> frm0 fc ->
    gfd_ok st0 ->
    implM psegs (gz_run strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel cfg payload)
      st0 POST
      (MS (mkR ra sp gp tp t0 t1 t2 S0 S1 (wz (A + 2)) (wz L) (wz PAY) (wz plen) a4 a5 a6 a7 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
          F (wz RTARGET_RUN) fc None m0 (seg_rom psegs)).
  Proof using All.
    intros until errv. intros HP0 CT0 LXS0 LXF0 SEW0 SOF0 XC0 [k ADP0] GOT0 AUX0 ST0 ERR0 MI0 FRM GFD0.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof LOC as LOC'. unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in LOC'; try (pose proof alloc_ceiling_range as CEIL_RANGE__).
    pose proof facts as (F1 & F2 & F3 & F4 & F5). pose proof LOSP as LOSP'.
    destruct (Drv_facts.RHEAP_libc_head _ _ _ HP0) as (cdt & thr & sec & tm1 & LIBC0).
    unfold gz_run, target_run_p. cbn [gbind gret ggops gzops gmalloc gfree].
    change (zlen payload) with (zlength payload). rewrite F3.
    change (Z.to_nat (Z.land cfg 3 + 1)) with (Z.to_nat calls).
    unfold RTARGET_RUN. unfold implM. iprefix.
    eapply (Drv_target.tr_pre ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 A L content lo LOG LOSP');
      [exact ST0| exact MI0| exact ADP0| exact GOT0| unfold RLIBC_HEAD; exact LIBC0|].
    intros m1 j0 x1' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR1 ST1 MU1 WM1 MI1 ADP1 GOT1 LIBC1.
    unfold RTARGET_RUN_STACK, LX_FUZZ_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP', LOG.
    unfold Drv_target.PRE_W in MU1. cbv beta delta [MallocRep.wz] in TP |- *.
    pose proof (agree_on_of_munch _ _ _ MU1 WM1) as AG1.
    assert (OUT1 : forall a, (usp <= a \/ (0x2d000 <= a < 0x60000 /\ ~ drv_addr a) \/ (a < lo /\ (a < 0x10000 \/ 0x60000 <= a))) ->
                             outside [(usp - 128, usp); (0x3e9d0, 0x3e9d1); (0x5eb18, 0x5eb38); (0x5ec30, 0x5ec38)] a).
    { intros a Ha. unfold drv_addr, RINIT_FLAG, RATX_FIN in Ha. cbn. unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in LOC; try (pose proof alloc_ceiling_range as CEIL_RANGE__). lia. }
    assert (HP1 : RHEAP (gs_p st0) LB m1).
    { eapply HFRAME; [exact HP0| exact MU1| exact WM1|]. constructor; [left; cbn [fst]; unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in *; try (pose proof alloc_ceiling_range as CEIL_RANGE__); lia|].
      constructor; [| constructor; [| constructor; [| constructor]]]; right; left; cbn [fst snd]; unfold RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP; lia. }
    pose proof (HBR _ _ _ _ HP0 INB) as BRA. cbn [blk_addr blk_size fst snd] in BRA. unfold rblock_range, OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in BRA; try (pose proof alloc_ceiling_range as CEIL_RANGE__). destruct BRA as (BRA1 & BRA2 & BRA3 & BRA4 & BRA5).
    assert (CT1 : bytes_at psegs m1 A (to_bytes content)).
    { eapply bytes_at_agree; [exact AG1| exact CT0|]. intros a Ha. rewrite to_bytes_length in Ha. apply OUT1. right; right.
      pose proof (HBR _ _ _ _ HP0 INB) as (R1 & R2 & R3 & R4 & R5). cbn [blk_addr blk_size fst snd] in R4, R5. unfold zlength, OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in *; try (pose proof alloc_ceiling_range as CEIL_RANGE__). lia. }
    assert (LXS1 : lx_statics m1).
    { eapply lx_statics_agree; [exact AG1| | exact LXS0]. intros a Ha. apply OUT1. right; left.
      unfold lxs_addr, LX_GOT_STDERR, LX_STDERR_PTR, drv_addr, RINIT_FLAG, RATX_FIN in *. lia. }
    assert (LXF1 : zl_statics m1).
    { eapply zl_statics_agree; [exact AG1| | exact LXF0]. intros a Ha. apply OUT1. right; left. unfold zls_addr, ZL_RELRO_LO, ZL_RELRO_HI, ZL_GOT_LO, ZL_GOT_HI, ZH_STATICS, ZL_MREPL, drv_addr, RINIT_FLAG, RATX_FIN in *. lia. }
    assert (SEW1 : stderr_wfile0 m1).
    { eapply stderr_wfile0_agree; [exact AG1| | exact SEW0]. intros a Ha. apply OUT1. right; left. unfold stderr_addr, drv_addr, RINIT_FLAG, RATX_FIN in *. lia. }
    assert (SOF1 : stdout_file m1 (ps_so (gs_p st0))).
    { eapply stdout_file_agree; [exact AG1| | exact SOF0]. intros a Ha. apply OUT1. right; left. unfold stdout_addr, drv_addr, RINIT_FLAG, RATX_FIN in *. lia. }
    assert (XC1 : xcb_cells m1) by (eapply xcb_cells_agree; [exact AG1| intros a Ha; apply OUT1; right; left; unfold xcb_addr, REXIT_LOCK, drv_addr, RINIT_FLAG, RATX_FIN in *; lia| exact XC0]).
    assert (AUX1 : rauxv_ok m1 B).
    { eapply rauxv_ok_agree; [exact AG1| | | exact AUX0]; intros a Ha; apply OUT1; [left; lia| right; left]. unfold RAUXV_CELL, drv_addr, RINIT_FLAG, RATX_FIN in *. lia. }
    assert (ERR1 : rw_cells psegs m1 (errno_addr tp) [C4 errv]).
    { eapply rw_cells_agree; [exact AG1| exact ERR0|]. intros a Ha. apply OUT1. right; left. rewrite TP in Ha. unfold RMallocRep.RATP in Ha. rewrite unsigned_lit in Ha by lia. cbn in Ha. unfold drv_addr, RINIT_FLAG, RATX_FIN. lia. }
    assert (PRES1 : rdrv_pres LB usp m0 m1).
    { eapply Drv_target.lx_pres_of_munch; [exact MU1| exact WM1|]. intros a [HX [Ha|[(b & Hb & Hr)|[Ha Hs]]]]; apply OUT1.
      - left. lia.
      - right; right. pose proof (HBR _ _ _ _ HP0 Hb) as (R1 & R2 & R3 & R4 & R5). unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in *; try (pose proof alloc_ceiling_range as CEIL_RANGE__). lia.
      - right; left. split; [exact Ha|]. intros Hi. apply HX. unfold DRVW, drv_addr, LXW_ZH, LXW_STDERR, RINIT_FLAG, RATX_FIN in *. cbn. lia. }
    clear AG1 OUT1 MU1 WM1 CT0 LXS0 LXF0 SOF0 XC0 AUX0 ERR0 ADP0 GOT0 LIBC0 ST0 MI0.
    unfold RINIT_FLAG in *.
    eapply (Drv_target.tr_mid ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 A cap L content CR LEN1 CAP L0 L6);
      [exact FR1| exact MI1| exact CT1| |].
    -
      intros a0'' a1'' NZ. replace (plen =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ).
      cbv beta delta [MallocRep.wz]. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm st0 POST msx) end.
      mred. cbn [g_malloc]. apply implM_bind_assoc. apply implM_bind_assoc. eapply implM_bind.
      { apply implM_lift_keep. unfold RMALLOC_SYM in MALLOC.
        eapply (MALLOC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m1 (gs_p st0) LB plen lo B errv);
          [exact HP1| exact AUX1| rewrite unsigned_lit by lia; lia| rewrite unsigned_lit by lia; exact ST1| exact LOC
          | rewrite unsigned_lit by lia; unfold RMALLOC_STACK; lia| exact ERR1| exact MI1| exact TP| reflexivity| lia]. }
      cbv beta. intros r st1 ms1 [PO [EFD1 EFS1]].
      pose proof (gfd_ok_same st0 st1 EFD1 EFS1 GFD0) as GFD1.
      destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & errv2 & -> & MI2 & ST2 & ERR2 & AUX2 & HPR & EFA & ESO & RES).
      rewrite !unsigned_lit in ST2 by lia. rewrite !unsigned_lit in HPR by lia.
      replace (ret_pc (Z_to_bv 64 0x16758)) with (Z_to_bv 64 0x16758) by (symmetry; rpc).
      pose proof (agree_of_heap_pres _ _ _ _ HPR) as AG2.
      assert (FR2 : rw_cells psegs m2 (usp + -80) [CB 8 j0; C8 S7; C8 S6; C8 S5; C8 S4; C8 S3; C8 S2; C8 S1; C8 S0; C8 ra]).
      { eapply rw_cells_agree; [exact AG2| exact FR1| intros a Ha; left; cbn in Ha; lia]. }
      assert (LXS2 : lx_statics m2).
      { eapply lx_statics_agree; [exact AG2| | exact LXS1]. intros a Ha. cli_gz. unfold lxs_addr, LX_GOT_STDERR, LX_STDERR_PTR in *. lia. }
      assert (LXF2 : zl_statics m2).
      { eapply zl_statics_agree; [exact AG2| | exact LXF1]. intros a Ha. cli_gz. unfold zls_addr, ZL_RELRO_LO, ZL_RELRO_HI, ZL_GOT_LO, ZL_GOT_HI, ZH_STATICS, ZL_MREPL in *. lia. }
      assert (SEW2 : stderr_wfile0 m2).
      { eapply stderr_wfile0_agree; [exact AG2| | exact SEW1]. intros a Ha. cli_gz. unfold stderr_addr in *. lia. }
      assert (SOF2 : stdout_file m2 (ps_so (gs_p st1))).
      { rewrite ESO. eapply stdout_file_agree; [exact AG2| | exact SOF1]. intros a Ha. cli_gz. unfold stdout_addr in *. lia. }
      assert (XC2 : xcb_cells m2) by (eapply xcb_cells_agree; [exact AG2| intros a Ha; cli_gz; unfold xcb_addr, REXIT_LOCK in *; lia| exact XC1]).
      assert (ADP2 : adp_cells ATX1 m2).
      { eapply adp_cells_agree; [exact AG2| | exact ADP1]. intros a Ha. cli_gz. unfold drv_addr, RINIT_FLAG, RATX_FIN in *. lia. }
      assert (CT2 : bytes_at psegs m2 A (to_bytes content)).
      { eapply bytes_at_agree; [exact AG2| exact CT1|]. intros a Ha. rewrite to_bytes_length in Ha. right; right. exists (p, A, cap). split; [exact INB|]. cbn [blk_addr blk_size fst snd]. unfold zlength in *. lia. }
      assert (PRES2 : rdrv_pres LB usp m0 m2).
      { eapply rdrv_pres_trans; [exact PRES1|]. apply rdrv_pres_of_heap. eapply rheap_pres_weaken; [exact HPR| lia| auto]. }
      destruct r as [pb|].
      +
        destruct RES as (A' & junk & -> & BR & HP2 & BLK & _).
        mred. apply implM_bind_assoc. apply (implM_pick_z psegs _ _ _ _ A'). mred. apply implM_retb. mred. apply implM_retb. mred.
        pose proof BR as BR0. unfold rblock_range, OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in BR0; try (pose proof alloc_ceiling_range as CEIL_RANGE__). destruct BR0 as (BQ1 & BQ2 & BQ3 & BQ4 & BQ5).
        unfold implM. iprefix. zstep. if_cases HA; [apply Drv_target.wz_eqb0 in HA; lia|].
        do 3 zstep. zstep.
        pose proof (Drv_target.payload_bytes sp A L content L0 L6 _ CT2) as PB2.
        assert (SEP : PAY + plen <= A' \/ A' + plen <= PAY).
        { pose proof (HBD _ _ _ _ _ HP2 (or_intror _ INB) (or_introl eq_refl)) as D. cbn [blk_id blk_addr blk_size fst snd] in D.
          pose proof (HND _ _ _ HP2) as ND. cbn [map blk_id fst] in ND. inversion ND as [|x l NI ND']; subst.
          assert (NE : p <> pb) by (intros E; apply NI; rewrite <- E; apply in_map_iff; exists (p, A, cap); split; [reflexivity| exact INB]).
          specialize (D NE). unfold Drv_target.PAY, Drv_target.plen in *. unfold zlength in *. lia. }
        eapply evt_cut.
        { eapply (F_memcpy.memcpy_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (to_bytes payload) junk);
            rewrite ?unsigned_lit by (unfold Drv_target.PAY, zlength in *; lia);
            [exact PB2| rewrite to_bytes_length; unfold zlength in F3; lia| exact BLK| exact SEP| exact MI2]. }
        cbv beta. intros ms3 PO.
        destruct PO as (v0 & v1 & v2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & m3 & -> & MU3 & WM3 & MI3 & BLK3 & PB3).
        rewrite !unsigned_lit in MU3 by (unfold Drv_target.PAY, zlength in *; lia). rewrite !unsigned_lit in BLK3 by lia. rewrite !unsigned_lit in PB3 by (unfold Drv_target.PAY, zlength in *; lia).
        replace (ret_pc (Z_to_bv 64 0x1676c)) with (Z_to_bv 64 0x1676c) by (symmetry; rpc).
        pose proof (agree_on_of_munch _ _ _ MU3 WM3) as AG3.
        assert (OUT3 : forall a, (0x10000 <= a < 0x60000 \/ lo <= a \/ in_block LB a) -> outside [(A', A' + plen)] a).
        { intros a Ha. cbn. destruct Ha as [Ha|[Ha|(b & Hb & Hr)]]; [lia| lia|].
          pose proof (HBD _ _ _ _ _ HP2 (or_intror _ Hb) (or_introl eq_refl)) as D. cbn [blk_id blk_addr blk_size fst snd] in D.
          pose proof (HND _ _ _ HP2) as ND. cbn [map blk_id fst] in ND. inversion ND as [|x l NI ND']; subst.
          assert (NE : blk_id b <> pb) by (intros E; apply NI; rewrite <- E; apply in_map; exact Hb).
          specialize (D NE). lia. }
        assert (XC3 : xcb_cells m3) by (eapply xcb_cells_agree; [exact AG3| intros a Ha; cl3_gz OUT3; unfold xcb_addr, REXIT_LOCK in *; lia| exact XC2]).
        assert (TE3 : TENV [] [(pb, A', plen)] A' (gs_p st1) m3).
        { unfold Drv_target.TENV, Drv_target.FRAME. cbn [app].
          split. { eapply HFRAME; [exact HP2| exact MU3| exact WM3|]. constructor; [| constructor]. right; right. exists (pb, A', plen). split; [left; reflexivity| cbn [blk_addr blk_size fst snd]; lia]. }
          split. { eapply lx_statics_agree; [exact AG3| | exact LXS2]. intros a Ha. cl3_gz OUT3. unfold lxs_addr, LX_GOT_STDERR, LX_STDERR_PTR in *. lia. }
          split. { eapply zl_statics_agree; [exact AG3| | exact LXF2]. intros a Ha. cl3_gz OUT3. unfold zls_addr, ZL_RELRO_LO, ZL_RELRO_HI, ZL_GOT_LO, ZL_GOT_HI, ZH_STATICS, ZL_MREPL in *. lia. }
          split. { eapply stderr_wfile0_agree; [exact AG3| | exact SEW2]. intros a Ha. cl3_gz OUT3. unfold stderr_addr in *. lia. }
          split. { eapply rauxv_ok_agree; [exact AG3| | | exact AUX2]; intros a Ha; apply OUT3; [right; left; unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in *; try (pose proof alloc_ceiling_range as CEIL_RANGE__); lia| left]. unfold RAUXV_CELL in *. lia. }
          split. { eapply stk_agree; [exact AG3| exact ST2| intros a Ha; apply OUT3; right; left; lia]. }
          split. { exists errv2. eapply rw_cells_agree; [exact AG3| exact ERR2|]. intros a Ha. cl3_gz OUT3. rewrite TP in Ha. unfold RMallocRep.RATP in Ha. rewrite unsigned_lit in Ha by lia. cbn in Ha. lia. }
          split; [exact MI3|].
          split. { eapply stdout_file_agree; [exact AG3| | exact SOF2]. intros a Ha. cl3_gz OUT3. unfold stdout_addr in *. lia. }
          split. { eapply adp_cells_agree; [exact AG3| | exact ADP2]. intros a Ha. cl3_gz OUT3. unfold drv_addr, RINIT_FLAG, RATX_FIN in *. lia. }
          split. { exists j0. eapply rw_cells_agree; [exact AG3| exact FR2|]. intros a Ha. apply OUT3. right; left. cbn in Ha. unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in *; try (pose proof alloc_ceiling_range as CEIL_RANGE__). lia. }
          split. { eapply rdrv_pres_trans; [exact PRES2|]. eapply Drv_target.lx_pres_of_munch; [exact MU3| exact WM3|].
                   intros a [HX [Ha|[Hb|[Ha Hs]]]]; apply OUT3; [right; left; unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in *; try (pose proof alloc_ceiling_range as CEIL_RANGE__); lia| right; right; exact Hb| left; lia]. }
          unfold payload_ok. destruct BLK3 as [[_ PBD] _]. cbn [cells_bytes cbytes] in PBD. rewrite app_nil_r in PBD.
          split; [exact PBD|]. split; [unfold Drv_target.payload; apply Drv_target.Forall_skipn; exact CR|]. split; [lia|]. split; [lia|]. split; [lia|].
          right. exists (pb, A', plen). split; [left; reflexivity|]. cbn [blk_addr blk_size fst snd]. lia. }

        zstep. zstep. zstep. zstep. apply evt_done.
        lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm st1 POST msx) end.
        replace (Z_to_bv 64 calls) with (Z_to_bv 64 (Z.of_nat (Z.to_nat calls))) by (f_equal; lia).
        apply (tr_loop_gz (Z.to_nat calls) [] [(pb, A', plen)] A' A' (Some (pb, A')) st1);
          [lia| lia| exact TE3| split; [reflexivity| split; reflexivity]| exact FRM| exact XC3| exact GFD1].
      +
        destruct RES as [-> HP2].
        mred. apply implM_retb. mred. apply implM_retb. mred. apply implM_ret.
        zstep. if_true. zstep. zstep. do 9 zstep. zstep. zstep.
        release_frame FR2 ST2 (bv_unsigned sp).
        apply evt_done. unfold rtarget_run_gz_post. cbn [Z.eqb Z.ltb Z.b2z].
        exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F, fc, m2, errv2.
        split; [reflexivity|]. split; [lia|]. split; [exact MI2|]. split; [exact FRM|]. split; [exact ST2|].
        split; [exact ERR2|]. split; [exact AUX2|]. split; [exists []; exact HP2|].
        split; [exact LXS2|]. split; [exact LXF2|]. split; [apply stderr_wfile0_wfile; exact SEW2|]. split; [exact (RHEAP_ssp _ _ _ HP2)|]. split; [exact SOF2|]. split; [exact ADP2|]. exact PRES2.
    -
      intros a0'' a1'' EZ. rewrite (proj2 (Z.eqb_eq _ _) EZ).
      cbv beta delta [MallocRep.wz].
      zstep. zstep. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm st0 POST msx) end.
      mred. apply implM_retb. mred.
      assert (EP : payload = []) by (destruct payload; [reflexivity| unfold zlength in F3; cbn in F3; lia]).
      replace (Z_to_bv 64 calls) with (Z_to_bv 64 (Z.of_nat (Z.to_nat calls))) by (f_equal; lia).
      apply (tr_loop_gz (Z.to_nat calls) [] [] REMPTY 0 None st0); [lia| lia| | split; [reflexivity| split; reflexivity]| exact FRM| exact XC1| exact GFD0].
      unfold Drv_target.TENV, Drv_target.FRAME. cbn [app].
      split; [exact HP1|]. split; [exact LXS1|]. split; [exact LXF1|]. split; [exact SEW1|]. split; [exact AUX1|].
      split; [exact ST1|]. split; [exists errv; exact ERR1|]. split; [exact MI1|]. split; [exact SOF1|]. split; [exact ADP1|].
      split; [exists j0; exact FR1|]. split; [exact PRES1|].
      rewrite EP. unfold payload_ok, REMPTY, LX_EMPTY, zlength. cbn [to_bytes map length Z.of_nat].
      split; [apply bytes_at_nil; lia|]. split; [constructor|]. split; [lia|]. split; [lia|]. split; [lia|]. left; reflexivity.
  Qed.

End TR.

(** The adapter's [target_run] at gzio's image, over [GSt]: the kit's malloc / free / printf
    contracts, the harness's [fuzz_one_gz_stmt], and the "-1\n" line's printf ([emit_printf_m1_stmt]). *)
Theorem rtarget_run_gz_proof :
  rmalloc_stmt -> rfree_stmt -> rfree_null_stmt ->
  fuzz_one_gz_stmt strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel GZS ->
  @emit_printf_stmt PState ps_so set_so_ps -> @emit_printf_m1_stmt PState ps_so set_so_ps -> fwritex_stdout_stmt ->
  RHEAP_frame_stmt -> RHEAP_block_range_stmt -> RHEAP_blocks_nodup_stmt -> RHEAP_blocks_disjoint_stmt ->
  rtarget_run_gz_stmt strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel GZS.
Proof.
  intros MALLOC FREE FREE0 FUZZ EMIT EMIT_M1 FWXO HFRAME HBR HND HBD.
  unfold rtarget_run_gz_stmt. intros until errv.
  intros HP INB CT CR LEN1 CAP L0 L6 LXS LXF SEW SSP SOF XC ADP GOT AUX SPB B62 ST LOC LOG LOSP ERR TP MI FRM SP16 -> -> -> -> GFD
    SP47.
  eapply (tr_main_gz ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB p A cap L content B lo
            INB CR LEN1 CAP L0 L6 SPB B62 LOC LOG LOSP TP SP16 SP47 MALLOC FREE FREE0 FUZZ EMIT EMIT_M1 FWXO HFRAME HBR HND
            HBD m);
    eassumption.
Qed.
End Gz.
End WithCeiling0.
