(*                   (api r2          PLAIN, lps         ): D17b/DP/Tr2/Sp/P_vnote.v = w2 D17b/DP/Sp/P_vnote.v (md5         ) on
   r2,     path. ONE change: Sp/PSpFrame -> Tr2/PSpFrame (the walk uses only its exported VmCells / USpTac). Addresses through
   w2's r2 AddrP: the r2 code of dsl_note+0x0..+0x44, dsl_vnote+0x0..+0x44 and dsl_vnote_v+0x0..+0xc0 is the 11-15 code offset
   for offset (               *.txt): every step below re-checks it word by word. *)
(* RELOCATED Src_zlib_checksum_fuzzer_dsl -> Src_zlib_checksum_fuzzer_dsl (cross-target law dp7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]








 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrP.v md5                                 , map                *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel F_fmt_fp_lib Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg F_syscalls StdioFiles Stdio_kit F_fwrite_so F_fwrite_so_proof RDriver_iface RDriver_ctx.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg F_vsnprintf Pf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocRep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.   (*        r2: the r2 frame module (VmCells, USpTac) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_DSL_VNOTE_V : Z := AddrP.f_dsl_vnote_v.
(** stack below the CALLER's sp the note may use: shim 64 + dsl_vnote_v 272 + vsnprintf's chain (Pf VSN_DEPTH 5856) *)
Definition P_VNOTE_DEPTH : Z := 6192.
Definition DSL_OUT_MAX : Z := 262144.
Definition DSL_LINE_CLIP : Z := 239.

(** V after a note of clipped length [n]: out_bytes always counted, out_written only when emitted *)
Definition vnote_vmc (v : vmc) (n : Z) (emitted : bool) : vmc :=
  set_out v (mv_out_bytes v + n) (if emitted then mv_out_written v + n else mv_out_written v) (mv_digest v).

Definition vnote_emitted (v : vmc) (n : Z) : bool := (mv_terse v =? 0) && (mv_out_written v + n <=? DSL_OUT_MAX).

(** the same with dsl_note's digest fold (fold = 1): digest := FNV(digest, the clipped line's bytes) *)
Definition vnote_vmc_f (fold : bool) (lineb : list Z) (v : vmc) (n : Z) (emitted : bool) : vmc :=
  set_out v (mv_out_bytes v + n) (if emitted then mv_out_written v + n else mv_out_written v) (if fold then fnv_fold (mv_digest v) lineb else mv_digest v).
(** V inside dsl_vnote_v after "out_bytes += n" (and the fold): the rest only bumps out_written when the line is emitted *)
Definition vnote_vmc2 (v2 : vmc) (n : Z) (emitted : bool) : vmc :=
  set_out v2 (mv_out_bytes v2) (if emitted then mv_out_written v2 + n else mv_out_written v2) (mv_digest v2).
Lemma vnote_vmc2_f : forall (fold : bool) (lineb : list Z) v n (em : bool),
  vnote_vmc2 (set_out v (mv_out_bytes v + n) (mv_out_written v) (if fold then fnv_fold (mv_digest v) lineb else mv_digest v)) n em = vnote_vmc_f fold lineb v n em.
Proof. intros fold lineb v n em. destruct v; reflexivity. Qed.
Lemma vnote_emitted_set_out : forall v ob dg n, vnote_emitted (set_out v ob (mv_out_written v) dg) n = vnote_emitted v n.
Proof. intros v ob dg n. destruct v; reflexivity. Qed.
Lemma set_out_wf : forall v ob dg, vmc_wf v -> 0 <= ob < 2^64 -> 0 <= dg < 2^64 -> vmc_wf (set_out v ob (mv_out_written v) dg).
Proof. intros v ob dg WF HO HD. destruct WF; constructor; cbn; try assumption. Qed.
Definition P_DSL_NOTE : Z := AddrP.f_dsl_note.

Lemma land_ones64' : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma unsigned_lit8' : forall b, 0 <= b < 256 -> bv_unsigned (Z_to_bv 8 b) = b.
Proof. intros b H. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8)%Z with 256. apply Z.mod_small. exact H. Qed.
Lemma fnv_step_range' : forall h b, 0 <= fnv_step h b < 2^64.
Proof. intros h b. unfold fnv_step, m64. change ones64 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.
Lemma fnv_fold_range' : forall l h, 0 <= h < 2^64 -> 0 <= fnv_fold h l < 2^64.
Proof. intros l. induction l as [|b l IH]; intros h H; cbn [fnv_fold fold_left]; [exact H|]. apply IH. apply fnv_step_range'. Qed.
Lemma fnv_step_mul : forall h b, (Z_to_bv 64 (Z.lxor h b * 1099511628211) : word) = Z_to_bv 64 (fnv_step h b).
Proof. intros h b. unfold fnv_step, m64. change ones64 with (Z.ones 64). rewrite Z.land_ones by lia. unfold fnv_prime. rewrite Z.mul_comm. symmetry. apply Z_to_bv_mod64. Qed.

(** the fold loop of dsl_vnote_v,        -       : x10 walks the line bytes at A, x11 accumulates, x13 = end, x14 = prime, x15 scratch *)
Lemma tr_fold_loop : forall (post pre : list Z) (Q : machine_state -> Prop) (sp A E h : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 gp tp x5 x6 x7 x8 x9 x12 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31 : word),
  u8ro psegs m A (zb (pre ++ post)) -> Forall (fun c => 0 <= c < 256) (pre ++ post) -> post <> [] ->
  E = A + zlength (pre ++ post) -> 0 <= A -> E < 2^64 -> 0 <= h < 2^64 ->
  (forall y15 : word,
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 sp) gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 E) (Z_to_bv 64 (fnv_fold h post)) x12 (Z_to_bv 64 E) (Z_to_bv 64 1099511628211) y15 x16 x17
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31) F (Z_to_bv 64 (addr! (AddrP.f_dsl_vnote_v + 0x78))) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 sp) gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 (A + zlength pre)) (Z_to_bv 64 h) x12 (Z_to_bv 64 E) (Z_to_bv 64 1099511628211) x15 x16 x17
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31) F (Z_to_bv 64 (addr! (AddrP.f_dsl_vnote_v + 0x64))) fc None m (seg_rom psegs)).
Proof.
  induction post as [|b post IH]; intros pre Q sp A E h m F fc x1 gp tp x5 x6 x7 x8 x9 x12 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31
    PB BY NE EE A0 EB HR K; [exfalso; apply NE; reflexivity|].
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB. unfold zb in PBB. rewrite length_map in PBB.
  assert (BYb : 0 <= b < 256) by (apply Forall_app in BY; destruct BY as [_ BY2]; apply Forall_cons_iff in BY2; tauto).
  assert (LEN : zlength (pre ++ b :: post) = zlength pre + 1 + zlength post) by (unfold zlength; rewrite length_app; cbn [length]; lia).
  pose proof (zlength_nonneg' pre) as LP. pose proof (zlength_nonneg' post) as LQ.
  assert (NB : nth_error (zb (pre ++ b :: post)) (Z.to_nat (zlength pre)) = Some (Z_to_bv 8 b : byte)).
  { unfold zb. rewrite nth_error_map. unfold zlength. rewrite Nat2Z.id, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  pose proof (u8ro_read psegs _ A (zb (pre ++ b :: post)) (zlength pre) (Z_to_bv 8 b) (wa (A + zlength pre)) PB NB ltac:(lia) eq_refl) as RD0.
  (* lbu ; addi ; xor ; mul ; bne *)
  zstep. cbn beta. rewrite (unsigned_lit8' b) by lia.
  zstep. zstep. zstep. rewrite fnv_step_mul. pose proof (fnv_step_range' h b) as HR1.
  zstep.
  destruct post as [|b' post'].
  - replace (zlength (@nil Z)) with 0 in * by reflexivity.
    br_f_by Br ltac:(rewrite ?land_ones64', ?Z.mod_small in Br by lia; lia). clear Br. cbn [fnv_fold fold_left] in K. replace (A + zlength pre + 1) with E by lia. apply K.
  - br_t_by Br ltac:(rewrite ?land_ones64', ?Z.mod_small in Br by lia; pose proof (zlength_nonneg' post'); unfold zlength in *; cbn [Datatypes.length] in *; lia). clear Br.
    rewrite ?land_ones64', ?Z.mod_small by lia.
    replace (A + zlength pre + 1) with (A + zlength (pre ++ [b])) by (unfold zlength; rewrite length_app; cbn [length]; lia).
    eapply (IH (pre ++ [b])); try first [exact A0| exact EB| exact HR1| discriminate].
    + rewrite <- app_assoc. cbn [app]. exact PB.
    + rewrite <- app_assoc. cbn [app]. exact BY.
    + rewrite <- app_assoc. cbn [app]. exact EE.
    + intros y15. cbn [fnv_fold fold_left] in K. apply K.
Qed.

(** a consumed [implM] spec returns into more silent code of the caller (= DP/F_fwrite.implM_post_evt'') *)
Lemma implM_post_evt_sp : forall {St A} (c : M St A) s Q Q' ms,
  implM psegs c s Q ms -> (forall a s' ms', Q a s' ms' -> evt psegs (Q' a s') ms') ->
  implM psegs c s Q' ms.
Proof.
  intros St A c s Q Q' ms H HQ. unfold implM in *.
  assert (G : forall (t : itree node (exc (A * St))) (P P' : exc (A * St) -> machine_state -> Prop) ms0,
            impl psegs (at_node psegs) t P ms0 -> (forall r ms', P r ms' -> evt psegs (P' r) ms') -> impl psegs (at_node psegs) t P' ms0).
  { induction t as [r|nd k IH]; intros P P' ms0 H0 HP; cbn in *.
    - eapply evt_cut; [exact H0|]. intros ms' H'. apply HP. exact H'.
    - eapply evt_mono; [exact H0|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. eapply IH; eauto. }
  eapply G; [exact H|]. intros [|[a s']] ms' H'; cbn in *; [apply evt_done; exact I| apply HQ; exact H'].
Qed.

Section Vnote.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Hypothesis GS : forall s so, get_so (set_so so s) = so.
  Hypothesis SS : forall s so so', set_so so' (set_so so s) = set_so so' s.
  Hypothesis TW : towrite_stmt.
  Hypothesis VSN : vsnprintf_c_stmt.

  (** *** the tail of dsl_vnote_v from         (n = min(r, 239) in x12, fold = 0 in x9, V in x8; the line holds the rendering):
      out_bytes += n; terse / cap tests; out_written += n; fwrite; epilogue (back to the shim's ra) *)
  Definition vnv_tail_post (vf : vmc) (spv : Z) (gp tp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (ra s0v s1v : word)
      (vA : Z) (lo : Z) (canary : word) (m : word -> option byte)
      : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : word -> option byte),
      ms' = MS (mkR ra (Z_to_bv 64 (spv + 272)) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc'
      /\ munch [(lo, spv + 272); (vA + 144, vA + 168); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m m'
      /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ stk psegs m' lo (spv + 272)
      /\ VAT psegs m' vA vf
      /\ stdout_file m' (get_so st')
      /\ ssp_cells m' canary /\ stdout_ptr_cells m'.

  (** dsl_vnote_v's frame at sp-272 in THREE chunks with literal bases (the step automation needs literal cell sizes to address the
      saves): 8 unused bytes, the line band (rendering + junk), the saves s1 s0 ra at +248 *)

  Lemma vnv_tail2 : forall (spv vA n r lo : Z) (v : vmc) (st : St) (canary ra s0v s1v : word) (j0 : list byte) (lineb : list Z) (rest : list byte)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 gp tp x5 x6 x7 x9 x10 x11 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31 : word),
    let em := vnote_emitted v n in
    AddrP.img_hi <= lo -> lo + 1088 <= spv -> spv + 272 <= vA -> vA + 648 <= 2^47 ->
    VAT psegs m vA v -> vmc_wf v -> mv_out_written v + n < 2^64 ->
    n = Z.min r DSL_LINE_CLIP -> 1 <= r < 2^31 -> zlength lineb = n -> Forall (fun c => 0 <= c < 256) lineb ->
    rw_cells psegs m spv [CB 8 j0] -> rw_cells psegs m (spv + 8) [CB (Z.to_nat n) (zb lineb); CB (Z.to_nat (240 - n)) rest] ->
    rw_cells psegs m (spv + 248) [C8 s1v; C8 s0v; C8 ra] ->
    stk psegs m lo spv ->
    stdout_file m (get_so st) -> ssp_cells m canary -> stdout_ptr_cells m -> mem_inv psegs m -> frm0 fc ->
    implM psegs (if em then stdout_fwritex get_so set_so lineb else mret tt) st
          (vnv_tail_post (vnote_vmc2 v n em) spv gp tp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra s0v s1v vA lo canary m)
          (MS (mkR x1 (Z_to_bv 64 spv) gp tp x5 x6 x7 (Z_to_bv 64 vA) x9 x10 x11 (Z_to_bv 64 n) x13 x14 x15 x16 x17
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (Z_to_bv 64 (addr! (AddrP.f_dsl_vnote_v + 0x7c))) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. cbv zeta. intros LO0 LO SEPV VB V WF B2 EN RB LL BY FRJ FRL FRS ST SOF SSP SPC MI FRM.
    pose proof (munch_refl [(lo, spv + 272); (vA + 144, vA + 168); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    pose proof (wf_out_bytes v WF) as R1. pose proof (wf_out_written v WF) as R2. pose proof (wf_terse v WF) as R3. unfold zu64, zi31 in R1, R2, R3.
    unfold DSL_LINE_CLIP in EN. assert (NB : 1 <= n <= 239) by lia.
    pose proof SPC as SPC0. destruct SPC as [GOTC CONC]. unfold PGOT_STDOUT, PSTDOUT_CONST, MallocRep.wz in GOTC, CONC.
    pose proof SSP as SSP0. destruct SSP as [GOT GUARD]. change psegs with psegs in GOT, GUARD. unfold got_ssp, ssp_guard in GOT, GUARD.
    pose proof (munch_refl [(vA + 144, vA + 168)] m) as MUs. pose proof (wmono_refl psegs m) as WMs.
    vat_open V.
    (* the common epilogue from        : ld ra ; ld s0 ; ld s1 ; addi sp,272 ; ret *)
    assert (EPI : forall (m' : word -> option byte) (st' : St) (emitted : bool) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word)
        (F' : bvmap 5 word) (fc' : bv 32) (lc : list cell),
      rw_cells psegs m' spv [CB 8 j0] -> rw_cells psegs m' (spv + 8) lc ->
      rw_cells psegs m' (spv + 248) [C8 s1v; C8 s0v; C8 ra] -> cells_size lc = 240%nat -> stk psegs m' lo spv ->
      munch [(lo, spv + 272); (vA + 144, vA + 168); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
      VAT psegs m' vA (vnote_vmc2 v n emitted) -> stdout_file m' (get_so st') -> ssp_cells m' canary -> stdout_ptr_cells m' -> frm0 fc' ->
      evt psegs (vnv_tail_post (vnote_vmc2 v n emitted) spv gp tp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra s0v s1v vA lo canary m tt st')
          (MS (mkR y1 (Z_to_bv 64 spv) gp tp y5 y6 y7 (Z_to_bv 64 vA) x9 y10 y11 y12 y13 y14 y15 y16 y17
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31) F' (Z_to_bv 64 (addr! (AddrP.f_dsl_vnote_v + 0xb0))) fc' None m' (seg_rom psegs))).
    { intros m' st' emitted y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 F' fc' lc FRJ' FRL' FRS' KL ST' MU' WM' MI' V' SOF' SSP' SPC' FRM'.
      zstep. zstep. zstep. zstep.
      (* release the whole 272-byte frame: line band merged, then the three chunks appended *)
      assert (FRLm : rw_cells psegs m' (spv + 8) ([] ++ CB (cells_size lc) (cells_bytes lc) :: [])).
      { apply rw_cells_merge. cbn [app]. rewrite app_nil_r. exact FRL'. }
      cbn [app] in FRLm. rewrite KL in FRLm.
      assert (FRm : rw_cells psegs m' spv ([CB 8 j0] ++ [CB 240 (cells_bytes lc)] ++ [C8 s1v; C8 s0v; C8 ra])).
      { apply (proj2 (rw_cells_app psegs _ _ _ _)). split; [exact FRJ'|]. cbn [cells_size csize Nat.add].
        apply (proj2 (rw_cells_app psegs _ _ _ _)). split; [replace (spv + Z.of_nat 8) with (spv + 8) by lia; exact FRLm|].
        cbn [cells_size csize Nat.add]. replace (spv + Z.of_nat 8 + Z.of_nat 240) with (spv + 248) by lia. exact FRS'. }
      cbn [app] in FRm.
      release_frame FRm ST' (spv + 272). zstep.
      apply evt_done. unfold vnv_tail_post. do 18 eexists.
      split; [reflexivity|]. split; [exact FRM'|]. split; [exact MU'|]. split; [exact WM'|]. split; [exact MI'|].
      split; [exact ST'|]. split; [exact V'|]. split; [exact SOF'|]. split; [exact SSP'| exact SPC']. }
    eapply (implM_evt psegs). 2:{ intros ms' H; exact H. } cbv beta.
    (* lw terse ; bne terse,0 -> epilogue *)
    zstep. rewrite (sx32_small (mv_terse v)) by lia. zstep.
    unfold vnote_emitted, DSL_OUT_MAX.
    destruct (Z.eq_dec (mv_terse v) 0) as [T0|T1].
    2:{ (* terse: counted, not emitted *)
      br_t Bt. clear Bt. replace (mv_terse v =? 0) with false by (symmetry; apply Z.eqb_neq; exact T1). cbn [andb].
      apply evt_done. apply implM_ret.
      lazymatch type of MUs with munch _ _ ?mx => pose proof (stdout_file_munch _ m mx _ MUs WMs ltac:(intros a Ha; unfold stdout_addr in Ha; cbn; lia) SOF) as SOF1 end.
      eapply EPI; [exact FRJ| exact FRL| exact FRS| cbn; lia| exact ST| exact MU| exact WM| exact MI| | exact SOF1| split; [exact GOT| exact GUARD]| split; [exact GOTC| exact CONC]| exact FRM].
      unfold vnote_vmc2. vat_close. exact V. }
    br_f Bt. clear Bt. replace (mv_terse v =? 0) with true by (symmetry; apply Z.eqb_eq; exact T0). cbn [andb].
    (* ld out_written ; add ; lui 0x40 ;             < ow + n -> epilogue *)
    zstep. zstep. zstep. zstep.
    destruct (Z.leb_spec (mv_out_written v + n) 262144) as [CAPOK|CAPNO].
    2:{ br_t Bc. clear Bc. replace (mv_out_written v + n <=? 262144) with false by (symmetry; apply Z.leb_gt; lia).
      apply evt_done. apply implM_ret.
      lazymatch type of MUs with munch _ _ ?mx => pose proof (stdout_file_munch _ m mx _ MUs WMs ltac:(intros a Ha; unfold stdout_addr in Ha; cbn; lia) SOF) as SOF1 end.
      eapply EPI; [exact FRJ| exact FRL| exact FRS| cbn; lia| exact ST| exact MU| exact WM| exact MI| | exact SOF1| split; [exact GOT| exact GUARD]| split; [exact GOTC| exact CONC]| exact FRM].
      unfold vnote_vmc2. vat_close. exact V. }
    br_f Bc. clear Bc. replace (mv_out_written v + n <=? 262144) with true by (symmetry; apply Z.leb_le; lia).
    (* auipc ; ld [       ] ; ld [       ] ; sd out_written ; addi a0 = line ; li a1,1 ; jal fwrite *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done.
    lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?mx _) =>
      pose proof (stdout_file_munch _ m mx _ MUs WMs ltac:(intros a Ha; unfold stdout_addr in Ha; cbn; lia) SOF) as SOF2;
      assert (SRC : bytes_at psegs mx (spv + 8) (zb lineb))
        by (pose proof (rw_cells_bytes_at _ _ _ _ FRL) as B; cbn [cells_bytes cbytes] in B; rewrite app_nil_r in B;
            exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) B)))
    end.
    assert (LZB : length (zb lineb) = length lineb) by (unfold zb; apply length_map).
    eapply implM_post_evt_sp.
    { eapply (fwrite_stdout_proof get_so set_so) with (lo := lo) (canary := canary);
        [ exact GS | exact SS | exact TW | exact SOF2
        | rewrite unsigned_lit by lia; exact SRC | exact BY | unfold zlength in *; lia
        | reflexivity | rewrite LL; reflexivity | reflexivity
        | rewrite unsigned_lit by lia; exact ST | rewrite unsigned_lit by lia; unfold FWRITE_SO_DEPTH, OUT_DEPTH; lia | unfold GLOBALS_TOP; lia
        | rewrite unsigned_lit by lia; lia | rewrite unsigned_lit by lia; unfold zlength in *; lia
        | rewrite !unsigned_lit by lia; right; lia
        | rewrite unsigned_lit by lia; unfold zlength in *; right; lia
        | rewrite unsigned_lit by lia; unfold zlength in *; right; lia
        | split; [exact GOT| exact GUARD] | exact MI ]. }
    cbv beta. intros [] st2 ms2 PO2.
    destruct PO2 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m3 & -> & MU3 & WM3 & MI3 & ST3 & SOF3 & SSP3).
    rewrite unsigned_lit in MU3, ST3 by lia.
    rewrite (ret_pc_even (addr! (AddrP.f_dsl_vnote_v + 0xb0))) by (cbn; lia).
    (* everything above fwrite's sp and outside the FILE/buffer survived the call *)
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      lazymatch type of SRC with bytes_at _ ?mq _ _ =>
      assert (TR : forall A cs, rw_cells psegs mq A cs -> (spv <= A) -> A + Z.of_nat (cells_size cs) <= 2^64 -> rw_cells psegs mx A cs)
        by (intros A0 cs H HA HB; eapply (rw_cells_transport psegs _ mq mx); [exact H| exact MU3| exact WM3| cbn; lia]);
      assert (TRlo : forall A (w : word), rw_cells psegs mq A [C8 w] -> A + 8 <= AddrP.d___stdout_FILE -> rw_cells psegs mx A [C8 w])
        by (intros A0 w H HA; eapply (rw_cells_transport psegs _ mq mx); [exact H| exact MU3| exact WM3| cbn; lia])
      end end.
    pose proof (rw_cells_bound _ _ _ _ FRL) as BL. cbn [cells_size csize Nat.add] in BL.
    eapply EPI; [ apply TR; [exact FRJ| lia| cbn; lia] | apply TR; [exact FRL| lia| cbn; lia] | apply TR; [exact FRS| lia| cbn; lia] | cbn; lia
                | exact ST3 | | eapply wmono_trans; [exact WM| exact WM3] | exact MI3 | | exact SOF3 | exact SSP3
                | split; [apply TRlo; [exact GOTC| unfold PGOT_STDOUT; lia] | apply TRlo; [exact CONC| unfold PSTDOUT_CONST; lia]] | exact FRM ].
    - eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU3]. unfold sub_fp; cbn [outside]; intros; lia.
    - unfold vnote_vmc2. unfold VAT, vcells, vcells_lo, vcells_hi. vmcbn. apply TR; [exact V| lia| cbn; lia].
  Qed.


  (** *** the tail of dsl_vnote_v from        : "out_bytes += n; if (fold) digest = FNV(digest, line)" then [vnv_tail2] *)
  Lemma vnv_tail : forall (fold : bool) (fz : Z) (spv vA n r lo : Z) (v : vmc) (st : St) (canary ra s0v s1v : word) (j0 : list byte) (lineb : list Z) (rest : list byte)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 gp tp x5 x6 x7 x11 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31 : word),
    let em := vnote_emitted v n in
    (fold = false /\ fz = 0) \/ (fold = true /\ fz = 1) ->
    AddrP.img_hi <= lo -> lo + 1088 <= spv -> spv + 272 <= vA -> vA + 648 <= 2^47 ->
    VAT psegs m vA v -> vmc_wf v -> mv_out_bytes v + n < 2^64 -> mv_out_written v + n < 2^64 ->
    n = Z.min r DSL_LINE_CLIP -> 1 <= r < 2^31 -> zlength lineb = n -> Forall (fun c => 0 <= c < 256) lineb ->
    rw_cells psegs m spv [CB 8 j0] -> rw_cells psegs m (spv + 8) [CB (Z.to_nat n) (zb lineb); CB (Z.to_nat (240 - n)) rest] ->
    rw_cells psegs m (spv + 248) [C8 s1v; C8 s0v; C8 ra] ->
    stk psegs m lo spv ->
    stdout_file m (get_so st) -> ssp_cells m canary -> stdout_ptr_cells m -> mem_inv psegs m -> frm0 fc ->
    implM psegs (if em then stdout_fwritex get_so set_so lineb else mret tt) st
          (vnv_tail_post (vnote_vmc_f fold lineb v n em) spv gp tp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra s0v s1v vA lo canary m)
          (MS (mkR x1 (Z_to_bv 64 spv) gp tp x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 fz) (Z_to_bv 64 r) x11 (Z_to_bv 64 n) x13 x14 x15 x16 x17
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (Z_to_bv 64 (addr! (AddrP.f_dsl_vnote_v + 0x38))) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. cbv zeta. intros FZ LO0 LO SEPV VB V WF B1 B2 EN RB LL BY FRJ FRL FRS ST SOF SSP SPC MI FRM.
    pose proof (wf_out_bytes v WF) as R1. pose proof (wf_digest v WF) as RDG. unfold zu64 in R1, RDG.
    unfold DSL_LINE_CLIP in EN. assert (NB : 1 <= n <= 239) by lia.
    pose proof (munch_refl [(vA + 144, vA + 168)] m) as MUp. pose proof (wmono_refl psegs m) as WMp.
    pose proof (rw_cells_bytes_at _ _ _ _ FRL) as LB. cbn [cells_bytes cbytes] in LB. rewrite app_nil_r in LB.
    pose proof (proj1 (proj1 (bytes_at_app psegs _ (spv + 8) (zb lineb) rest) LB)) as LB1.
    assert (TR2 : forall m2, munch [(vA + 144, vA + 168)] m m2 -> wmono psegs m m2 -> mem_inv psegs m2 ->
              VAT psegs m2 vA (set_out v (mv_out_bytes v + n) (mv_out_written v) (if fold then fnv_fold (mv_digest v) lineb else mv_digest v)) ->
              forall y10 y11 y13 y14 y15,
              evt psegs (fun ms' => implM psegs (if vnote_emitted (set_out v (mv_out_bytes v + n) (mv_out_written v) (if fold then fnv_fold (mv_digest v) lineb else mv_digest v)) n
                                                   then stdout_fwritex get_so set_so lineb else mret tt) st
                   (vnv_tail_post (vnote_vmc2 (set_out v (mv_out_bytes v + n) (mv_out_written v) (if fold then fnv_fold (mv_digest v) lineb else mv_digest v)) n
                                      (vnote_emitted (set_out v (mv_out_bytes v + n) (mv_out_written v) (if fold then fnv_fold (mv_digest v) lineb else mv_digest v)) n))
                      spv gp tp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra s0v s1v vA lo canary m) ms')
                (MS (mkR x1 (Z_to_bv 64 spv) gp tp x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 fz) y10 y11 (Z_to_bv 64 n) y13 y14 y15 x16 x17
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31) F (Z_to_bv 64 (addr! (AddrP.f_dsl_vnote_v + 0x7c))) fc None m2 (seg_rom psegs))).
    { intros m2 MU2 WM2 MI2 V2 y10 y11 y13 y14 y15. apply evt_done.
      eapply implM_post_evt_sp.
      { eapply (vnv_tail2 spv vA n r lo _ st canary ra s0v s1v j0 lineb rest m2 F fc);
          [ exact LO0 | exact LO | exact SEPV | exact VB | exact V2 | apply set_out_wf; [exact WF| lia| destruct fold; [apply fnv_fold_range'; lia| lia]]
          | cbn; lia | unfold DSL_LINE_CLIP; exact EN | exact RB | exact LL | exact BY
          | eapply rw_cells_transport; [exact FRJ| exact MU2| exact WM2| cbn; lia]
          | eapply rw_cells_transport; [exact FRL| exact MU2| exact WM2| cbn; lia]
          | eapply rw_cells_transport; [exact FRS| exact MU2| exact WM2| cbn; lia]
          | eapply stk_transport_disjoint; [exact ST| exact MU2| exact WM2| cbn; lia]
          | eapply stdout_file_munch; [exact MU2| exact WM2| intros a Ha; unfold stdout_addr in Ha; cbn; lia| exact SOF]
          | destruct SSP as [G1 G2]; unfold F_syscalls.got_ssp, F_syscalls.ssp_guard in G1, G2 |- *; split; (eapply rw_cells_transport; [eassumption| exact MU2| exact WM2| cbn; unfold F_syscalls.got_ssp, F_syscalls.ssp_guard; lia])
          | destruct SPC as [C1 C2]; unfold PGOT_STDOUT, PSTDOUT_CONST, MallocRep.wz in C1, C2 |- *; split; (eapply rw_cells_transport; [eassumption| exact MU2| exact WM2| cbn; unfold PGOT_STDOUT, PSTDOUT_CONST; match goal with |- ?G => idtac "SPCG" G end; lia])
          | exact MI2 | exact FRM ]. }
      cbv beta. intros [] st2 ms2 PO2.
      destruct PO2 as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F2 & fc2 & m3 & -> & FRM2 & MU3 & WM3 & MI3 & ST3 & V3 & SOF3 & SSP3 & SPC3).
      apply evt_done. unfold vnv_tail_post. do 18 eexists.
      split; [reflexivity|]. split; [exact FRM2|].
      split; [eapply munch_trans; [eapply munch_weaken; [| exact MU2]; unfold sub_fp; cbn [outside]; intros; lia| exact MU3]|].
      split; [eapply wmono_trans; [exact WM2| exact WM3]|]. split; [exact MI3|]. split; [exact ST3|]. split; [exact V3|]. split; [exact SOF3|]. split; [exact SSP3| exact SPC3]. }
    vat_open V.
    eapply (implM_evt psegs). 2:{ intros ms' H; exact H. } cbv beta.
    (* ld out_bytes ; add ; sd out_bytes ; beq fold,0 *)
    zstep. zstep. zstep. zstep.
    rewrite <- vnote_vmc2_f. rewrite <- (vnote_emitted_set_out v (mv_out_bytes v + n) (if fold then fnv_fold (mv_digest v) lineb else mv_digest v) n).
    destruct FZ as [[-> ->]|[-> ->]].
    - br_t Bf. clear Bf. eapply TR2; [exact MUp| exact WMp| exact MI| vat_close; exact V].
    - br_f Bf. clear Bf.
      (* ld digest ; beq r,0 (no) ; addi x10 = line ; li ; add x13 ; slli ; addi -> the loop ; sd digest *)
      zstep. zstep. br_f Br. clear Br. zstep. zstep. zstep. zstep. zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
        pose proof (rw_cells_bytes_at _ _ _ _ FRL) as LBx; cbn [cells_bytes cbytes] in LBx; rewrite app_nil_r in LBx;
        pose proof (proj1 (proj1 (bytes_at_app psegs mx (spv + 8) (zb lineb) rest) LBx)) as LBy; clear LBx end.
      replace (Z_to_bv 64 (spv + 8) : word) with (Z_to_bv 64 (spv + 8 + zlength (@nil Z)) : word) by (cbn; rewrite Z.add_0_r; reflexivity).
      eapply (tr_fold_loop lineb [] _ spv (spv + 8) _ (mv_digest v)).
      1: cbn [app]; exact LBy. 1: cbn [app]; exact BY. 1: intros E0; subst lineb; unfold zlength in LL; cbn [Datatypes.length Z.of_nat] in LL; lia.
      1: cbn [app]; lia. 1: lia. 1: lia. 1: lia.
      intros y15. zstep.
      eapply TR2; [exact MUp| exact WMp| exact MI| vat_close; exact V].
  Qed.

  (** *** dsl_vnote(V, fmt, a2, ..., a7, stack words) at         from target_run: a0 = &V = vA, a1 = fmt (a .rodata literal),
      a2..a7 and [stw] (the caller's outgoing stack words at its sp) = the conversion arguments *)
  Definition P_vnote_postf (fold : bool) (lineb : list Z) (sp : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (ra : word)
      (vA : Z) (v : vmc) (n : Z) (emitted : bool) (lo : Z) (canary : word) (m : word -> option byte)
      : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : word -> option byte),
      ms' = MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc'
      /\ munch [(lo, sp); (vA + 144, vA + 168); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m m'
      /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ stk psegs m' lo sp
      /\ VAT psegs m' vA (vnote_vmc_f fold lineb v n emitted)
      /\ stdout_file m' (get_so st')
      /\ ssp_cells m' canary /\ stdout_ptr_cells m'.

  Definition P_vnote_post := P_vnote_postf false [].
  Lemma vnote_vmc_f_false : forall lineb v n em, vnote_vmc_f false lineb v n em = vnote_vmc v n em.
  Proof. intros. reflexivity. Qed.

  Lemma P_dsl_vnote_spec : forall (sp vA lo A : Z) (v : vmc) (st : St) (canary : word) (fmt : list Z) (args : list parg) (ps : list (list Z)) (r : Z)
      (stw : list word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 gp tp x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31 : word),
    let l := firstn (Z.to_nat DSL_LINE_CLIP) (concat ps) in let n := zlength l in let em := vnote_emitted v n in
    AddrP.img_hi <= lo -> lo + P_VNOTE_DEPTH <= sp -> sp + 8 * zlength stw <= vA -> vA + 648 <= 2^47 -> sp mod 16 = 0 ->
    VAT psegs m vA v -> vmc_wf v -> mv_out_bytes v + 239 < 2^64 -> mv_out_written v + 239 < 2^64 ->
    fmt_static A fmt = true -> args_static ([x12; x13; x14; x15; x16; x17] ++ stw) args ->
    printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] -> 1 <= zlength (concat ps) < 2^31 ->
    Forall (fun c => 0 <= c < 256) (concat ps) ->
    bytes_at psegs m sp (u64s stw) ->
    stk psegs m lo sp -> stdout_file m (get_so st) -> ssp_cells m canary -> stdout_ptr_cells m -> mem_inv psegs m -> frm0 fc ->
    implM psegs (if em then stdout_fwritex get_so set_so l else mret tt) st
          (P_vnote_post sp gp tp x8 x9 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x1 vA v n em lo canary m)
          (MS (mkR x1 (Z_to_bv 64 sp) gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 A) x12 x13 x14 x15 x16 x17
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (Z_to_bv 64 P_DSL_VNOTE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. cbv zeta. intros LO0 LO STW VB SP16 V WF B1 B2 FS AS PP FPC LR BYc STWB ST SOF SSP SPC MI FRM.
    unfold P_VNOTE_DEPTH, DSL_LINE_CLIP in *.
    pose proof (printf_pieces_length _ _ _ _ PP) as ER.
    assert (LSW : 0 <= zlength stw) by (unfold zlength; lia).
    pose proof (bytes_at_bound _ _ _ _ STWB) as STB. rewrite u64s_length in STB.
    pose proof (munch_refl [(lo, sp); (vA + 144, vA + 168); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    pose proof (munch_refl [(lo, sp)] m) as MUs. pose proof (wmono_refl psegs m) as WMs.
    pose proof SSP as SSP0. destruct SSP as [GOT GUARD]. change psegs with psegs in GOT, GUARD. unfold got_ssp, ssp_guard in GOT, GUARD.
    pose proof SPC as SPC0. destruct SPC as [GOTC CONC]. unfold PGOT_STDOUT, PSTDOUT_CONST, MallocRep.wz in GOTC, CONC.
    unfold P_DSL_VNOTE.
    eapply (implM_evt psegs). 2:{ intros ms' H; exact H. } cbv beta.
    (* the shim: addi sp,-64 ; sd ra,8 ; mv x5,a1 ; sd a6,48 ; sd a7,56 ; sd a2,16 ; sd a3,24 ; sd a4,32 ; sd a5,40 ; addi a1=sp+16 ; sd a1,0 ;
       addi a3=sp+16 ; li a1,0 ; mv a2,x5 ; jal dsl_vnote_v *)
    zstep. carve_frame 64%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* dsl_vnote_v: addi sp,-272 ; sd ra,264 ; sd s0,256 ; sd s1,248 ; mv s1,a1 ; mv s0,a0 ; addi a0=sp+8 ; li a1,240 ; jal vsnprintf *)
    zstep. carve_frame 272%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* name the frame pieces: FR0 = dsl_vnote_v's 272 bytes, FR = the shim's 64 *)
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    lazymatch goal with FR0 : rw_cells psegs mx (sp + -336) [CB 248 ?jj; C8 x9; C8 x8; C8 ?rav], FR : rw_cells psegs mx (sp + -64) (C8 ?w0 :: C8 x1 :: ?vas) |- _ =>
      pose proof (rw_cells_split_CB psegs mx (sp + -336) [] 248 jj [C8 x9; C8 x8; C8 rav] [8; 240]%nat FR0 eq_refl) as FR0s;
      cbn [mk_CB_cells app] in FR0s;
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) FR0s) as [FRJ FRDS]; cbn [cells_size csize Nat.add] in FRDS;
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) FRDS) as [DSTC FRS]; cbn [cells_size csize Nat.add] in FRS;
      pose proof (proj1 (rw_cells_app psegs _ _ [_; _] _) FR) as [FRlo FRva]; cbn [cells_size csize Nat.add] in FRva;
      clear FR0 FR0s FRDS
    end end.
    replace (sp + -336 + Z.of_nat 8) with (sp + -328) in DSTC by lia.
    replace (sp + -336 + Z.of_nat 8 + Z.of_nat 240) with (sp + -336 + 248) in FRS by lia.
    replace (sp + -64 + Z.of_nat 16) with (sp + -48) in FRva by lia.
    (* the va_area: the six register slots the shim stored, then the caller's stack words *)
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (VAA : va_area mx (sp + -48) ([x12; x13; x14; x15; x16; x17] ++ stw)) end.
    { unfold va_area. rewrite u64s_app. apply (proj2 (bytes_at_app _ _ _ _ _)). split.
      - pose proof (rw_cells_bytes_at _ _ _ _ FRva) as B. cbn [cells_bytes cbytes u64s app] in B |- *. rewrite ?app_nil_r in B |- *. exact B.
      - cbn [u64s length app Nat.add]. rewrite ?length_app, ?length_le8. cbn. replace (sp + -48 + 48) with sp by lia. exact STWB. }
    (* the call *)
    eapply evt_cut.
    { eapply (VSN _ (Z_to_bv 64 (sp + -336))) with (lo := lo) (canary := canary) (slots := [x12; x13; x14; x15; x16; x17] ++ stw);
        rewrite ?unsigned_lit by lia;
        [ reflexivity | reflexivity | reflexivity | reflexivity
        | exact DSTC | exact FS | exact VAA | exact AS | exact PP | exact FPC
        | exact ST | unfold VSN_DEPTH; lia | unfold GLOBALS_TOP; lia
        | split; [exact GOT| exact GUARD] | assumption | exact FRM
        | unfold VSN_N; lia | unfold VSN_N; lia | lia
        | unfold zlength in *; rewrite ?length_app; cbn [length Nat.add]; lia
        | left; unfold VSN_N; lia ]. }
    cbv beta. intros ms1 PO1.
    destruct PO1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & Ft & fc1 & junk1 & m1 & -> & MU1 & WM1 & MI1 & FRM1 & FtF & ST1 & SSP1 & LINE1).
    rewrite ?unsigned_lit in MU1, ST1 by lia.
    rewrite (ret_pc_even (addr! (AddrP.f_dsl_vnote_v + 0x24))) by (cbn; lia).
    unfold VSN_N in MU1, LINE1.
    lazymatch type of MU1 with munch _ ?mq _ =>
      pose proof (stdout_file_munch _ m mq _ MUs WMs ltac:(intros a Ha; unfold stdout_addr in Ha; cbn; lia) SOF) as SOF0;
      pose proof (stdout_file_munch _ mq m1 _ MU1 WM1 ltac:(intros a Ha; unfold stdout_addr in Ha; cbn; lia) SOF0) as SOFt;
      transport_after_call psegs mq m1 MU1 WM1 end.
    clear FR VAA SOF SOF0. try clear STWB.
    pose proof (rw_cells_transport psegs _ m m1 _ _ V MUs WMs ltac:(cbn; lia)) as V1. clear V.
    set (o := concat ps) in *. subst r. set (rr := zlength o) in *.
    (* blt rr,0 (never) ; li x11,239 ; mv x12,rr ; bltu rr,239 ; [li x12,239] ->         with x12 = min rr 239 *)
    zstep. br_f Bneg. clear Bneg. zstep. zstep. zstep.
    (* the line band in vnv_tail's two-cell form *)
    assert (KEQ : Z.min (zlength o) (240 - 1) = Z.min rr 239) by (subst rr; f_equal; lia).
    rewrite KEQ in LINE1.
    assert (FEQ : firstn (Z.to_nat (Z.min rr 239)) o = firstn (Z.to_nat 239) o).
    { destruct (Z.le_gt_cases rr 239) as [LE|GT].
      - rewrite Z.min_l by lia. subst rr. unfold zlength. rewrite Nat2Z.id. rewrite firstn_all. symmetry. apply firstn_all2. unfold zlength in LE. lia.
      - rewrite Z.min_r by lia. reflexivity. }
    rewrite FEQ in LINE1.
    assert (LINE2 : rw_cells psegs m1 (sp + -328) ([CB (Z.to_nat (Z.min rr 239)) (zb (firstn (Z.to_nat 239) o))] ++
                      CB (cells_size [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (240 - 1 - Z.min rr 239)) junk1]) (cells_bytes [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (240 - 1 - Z.min rr 239)) junk1]) :: [])).
    { apply rw_cells_merge. cbn [app]. exact LINE1. }
    cbn [cells_size csize cells_bytes cbytes app Nat.add] in LINE2. rewrite app_nil_r in LINE2.
    match type of LINE2 with context [CB ?k (Z_to_bv 8 0 :: junk1)] =>
      replace k with (Z.to_nat (240 - Z.min rr 239)) in LINE2 by lia end.
    assert (TAIL : forall (m2 : word -> option byte) (y11 : word),
      m2 = m1 ->
      evt psegs (implM psegs (if vnote_emitted v (zlength (firstn (Z.to_nat 239) o)) then stdout_fwritex get_so set_so (firstn (Z.to_nat 239) o) else mret tt) st
                   (P_vnote_post sp gp tp x8 x9 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x1 vA v (zlength (firstn (Z.to_nat 239) o))
                      (vnote_emitted v (zlength (firstn (Z.to_nat 239) o))) lo canary m))
        (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_dsl_vnote_v + 0x24))) (Z_to_bv 64 (sp + -336)) gp tp t0' t1' t2' (Z_to_bv 64 vA) (Z_to_bv 64 0) (Z_to_bv 64 rr) y11 (Z_to_bv 64 (Z.min rr 239)) a3' a4' a5' a6' a7'
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') Ft (Z_to_bv 64 (addr! (AddrP.f_dsl_vnote_v + 0x38))) fc1 None m2 (seg_rom psegs))).
    2:{ destruct (Z.ltb_spec rr 239) as [LT|GE].
        - br_t Bm. clear Bm. rewrite Z.min_l in TAIL by lia. apply TAIL. reflexivity.
        - br_f Bm. clear Bm. zstep. rewrite Z.min_r in TAIL by lia. apply TAIL. reflexivity. }
    intros m2 y11 ->.
    replace (sp + -328) with (sp + -336 + 8) in LINE2 by lia.
    assert (LL : zlength (firstn (Z.to_nat 239) o) = Z.min rr 239).
    { subst rr. unfold zlength. rewrite length_firstn. lia. }
    apply evt_done. rewrite !LL.
    eapply implM_post_evt_sp.
    { eapply (vnv_tail false 0 (sp + -336) vA (Z.min rr 239) rr lo v st canary _ x8 x9) with (lineb := firstn (Z.to_nat 239) o);
        [ left; split; reflexivity | exact LO0 | lia | lia | exact VB | exact V1 | exact WF | lia | lia | reflexivity | exact LR
        | exact LL | apply Forall_firstn'; exact BYc
        | exact FRJ | exact LINE2 | exact FRS | exact ST1
        | exact SOFt | split; [exact GOT| exact GUARD] | split; [exact GOTC| exact CONC] | exact MI1 | exact FRM1 ]. }
    cbv beta. intros [] st2 ms2 PO2.
    destruct PO2 as (t0'' & t1'' & t2'' & a0'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & F2 & fc2 & m3 & -> & FRM2 & MU2 & WM2 & MI2 & ST2 & V2 & SOF2 & SSP2 & SPC2).
    replace (sp + -336 + 272) with (sp + -64) in * by lia.
    rewrite (ret_pc_even (addr! (AddrP.f_dsl_vnote + 0x3c))) by (cbn; lia).
    (* the shim's epilogue: ld ra,8 ; addi sp,64 ; ret *)
    pose proof (rw_cells_transport psegs _ m1 m3 _ _ FRlo MU2 WM2 ltac:(cbn; lia)) as FRlo3.
    pose proof (rw_cells_transport psegs _ m1 m3 _ _ FRva MU2 WM2 ltac:(cbn; lia)) as FRva3.
    zstep. zstep. zstep.
    (* release the shim frame *)
    assert (FRsh : rw_cells psegs m3 (sp + -64) ([C8 (Z_to_bv 64 (sp + -48)); C8 x1] ++ [C8 x12; C8 x13; C8 x14; C8 x15; C8 x16; C8 x17])).
    { apply (proj2 (rw_cells_app psegs _ _ _ _)). split; [exact FRlo3|]. cbn [cells_size csize Nat.add]. replace (sp + -64 + Z.of_nat 16) with (sp + -48) by lia. exact FRva3. }
    cbn [app] in FRsh.
    assert (FRsh2 : rw_cells psegs m3 (sp + -64) ([] ++ CB (cells_size [C8 (Z_to_bv 64 (sp + -48)); C8 x1; C8 x12; C8 x13; C8 x14; C8 x15; C8 x16; C8 x17])
                                                        (cells_bytes [C8 (Z_to_bv 64 (sp + -48)); C8 x1; C8 x12; C8 x13; C8 x14; C8 x15; C8 x16; C8 x17]) :: [])).
    { apply rw_cells_merge. cbn [app]. rewrite ?app_nil_r. exact FRsh. }
    cbn [app cells_size csize Nat.add] in FRsh2.
    release_frame FRsh2 ST2 sp. replace (sp + -64 + 64) with sp by lia.
    apply evt_done. unfold P_vnote_post, P_vnote_postf. do 18 eexists.
    split; [reflexivity|]. split; [exact FRM2|].
    split. { eapply munch_trans; [| eapply munch_weaken; [| exact MU2]; unfold sub_fp; cbn [outside]; intros; lia].
             eapply munch_weaken; [| exact MUs]; unfold sub_fp; cbn [outside]; intros; lia. }
    split; [eapply wmono_trans; [exact WMs| exact WM2]|].
    split; [exact MI2|]. split; [exact ST2|]. split; [exact V2|]. split; [exact SOF2|]. split; [exact SSP2| exact SPC2].
  Qed.
  (** *** dsl_note(V, fmt, ...) at        : the same shim with fold = 1 (the clipped line is folded into V.digest) *)
  Lemma P_dsl_note_spec : forall (sp vA lo A : Z) (v : vmc) (st : St) (canary : word) (fmt : list Z) (args : list parg) (ps : list (list Z)) (r : Z)
      (stw : list word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 gp tp x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31 : word),
    let l := firstn (Z.to_nat DSL_LINE_CLIP) (concat ps) in let n := zlength l in let em := vnote_emitted v n in
    AddrP.img_hi <= lo -> lo + P_VNOTE_DEPTH <= sp -> sp + 8 * zlength stw <= vA -> vA + 648 <= 2^47 -> sp mod 16 = 0 ->
    VAT psegs m vA v -> vmc_wf v -> mv_out_bytes v + 239 < 2^64 -> mv_out_written v + 239 < 2^64 ->
    fmt_static A fmt = true -> args_static ([x12; x13; x14; x15; x16; x17] ++ stw) args ->
    printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] -> 1 <= zlength (concat ps) < 2^31 ->
    Forall (fun c => 0 <= c < 256) (concat ps) ->
    bytes_at psegs m sp (u64s stw) ->
    stk psegs m lo sp -> stdout_file m (get_so st) -> ssp_cells m canary -> stdout_ptr_cells m -> mem_inv psegs m -> frm0 fc ->
    implM psegs (if em then stdout_fwritex get_so set_so l else mret tt) st
          (P_vnote_postf true l sp gp tp x8 x9 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x1 vA v n em lo canary m)
          (MS (mkR x1 (Z_to_bv 64 sp) gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 A) x12 x13 x14 x15 x16 x17
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (Z_to_bv 64 P_DSL_NOTE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. cbv zeta. intros LO0 LO STW VB SP16 V WF B1 B2 FS AS PP FPC LR BYc STWB ST SOF SSP SPC MI FRM.
    unfold P_VNOTE_DEPTH, DSL_LINE_CLIP in *.
    pose proof (printf_pieces_length _ _ _ _ PP) as ER.
    assert (LSW : 0 <= zlength stw) by (unfold zlength; lia).
    pose proof (bytes_at_bound _ _ _ _ STWB) as STB. rewrite u64s_length in STB.
    pose proof (munch_refl [(lo, sp); (vA + 144, vA + 168); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    pose proof (munch_refl [(lo, sp)] m) as MUs. pose proof (wmono_refl psegs m) as WMs.
    pose proof SSP as SSP0. destruct SSP as [GOT GUARD]. change psegs with psegs in GOT, GUARD. unfold got_ssp, ssp_guard in GOT, GUARD.
    pose proof SPC as SPC0. destruct SPC as [GOTC CONC]. unfold PGOT_STDOUT, PSTDOUT_CONST, MallocRep.wz in GOTC, CONC.
    unfold P_DSL_NOTE.
    eapply (implM_evt psegs). 2:{ intros ms' H; exact H. } cbv beta.
    (* the shim: addi sp,-64 ; sd ra,8 ; mv x5,a1 ; sd a6,48 ; sd a7,56 ; sd a2,16 ; sd a3,24 ; sd a4,32 ; sd a5,40 ; addi a1=sp+16 ; sd a1,0 ;
       addi a3=sp+16 ; li a1,0 ; mv a2,x5 ; jal dsl_vnote_v *)
    zstep. carve_frame 64%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* dsl_vnote_v: addi sp,-272 ; sd ra,264 ; sd s0,256 ; sd s1,248 ; mv s1,a1 ; mv s0,a0 ; addi a0=sp+8 ; li a1,240 ; jal vsnprintf *)
    zstep. carve_frame 272%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* name the frame pieces: FR0 = dsl_vnote_v's 272 bytes, FR = the shim's 64 *)
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    lazymatch goal with FR0 : rw_cells psegs mx (sp + -336) [CB 248 ?jj; C8 x9; C8 x8; C8 ?rav], FR : rw_cells psegs mx (sp + -64) (C8 ?w0 :: C8 x1 :: ?vas) |- _ =>
      pose proof (rw_cells_split_CB psegs mx (sp + -336) [] 248 jj [C8 x9; C8 x8; C8 rav] [8; 240]%nat FR0 eq_refl) as FR0s;
      cbn [mk_CB_cells app] in FR0s;
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) FR0s) as [FRJ FRDS]; cbn [cells_size csize Nat.add] in FRDS;
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) FRDS) as [DSTC FRS]; cbn [cells_size csize Nat.add] in FRS;
      pose proof (proj1 (rw_cells_app psegs _ _ [_; _] _) FR) as [FRlo FRva]; cbn [cells_size csize Nat.add] in FRva;
      clear FR0 FR0s FRDS
    end end.
    replace (sp + -336 + Z.of_nat 8) with (sp + -328) in DSTC by lia.
    replace (sp + -336 + Z.of_nat 8 + Z.of_nat 240) with (sp + -336 + 248) in FRS by lia.
    replace (sp + -64 + Z.of_nat 16) with (sp + -48) in FRva by lia.
    (* the va_area: the six register slots the shim stored, then the caller's stack words *)
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (VAA : va_area mx (sp + -48) ([x12; x13; x14; x15; x16; x17] ++ stw)) end.
    { unfold va_area. rewrite u64s_app. apply (proj2 (bytes_at_app _ _ _ _ _)). split.
      - pose proof (rw_cells_bytes_at _ _ _ _ FRva) as B. cbn [cells_bytes cbytes u64s app] in B |- *. rewrite ?app_nil_r in B |- *. exact B.
      - cbn [u64s length app Nat.add]. rewrite ?length_app, ?length_le8. cbn. replace (sp + -48 + 48) with sp by lia. exact STWB. }
    (* the call *)
    eapply evt_cut.
    { eapply (VSN _ (Z_to_bv 64 (sp + -336))) with (lo := lo) (canary := canary) (slots := [x12; x13; x14; x15; x16; x17] ++ stw);
        rewrite ?unsigned_lit by lia;
        [ reflexivity | reflexivity | reflexivity | reflexivity
        | exact DSTC | exact FS | exact VAA | exact AS | exact PP | exact FPC
        | exact ST | unfold VSN_DEPTH; lia | unfold GLOBALS_TOP; lia
        | split; [exact GOT| exact GUARD] | assumption | exact FRM
        | unfold VSN_N; lia | unfold VSN_N; lia | lia
        | unfold zlength in *; rewrite ?length_app; cbn [length Nat.add]; lia
        | left; unfold VSN_N; lia ]. }
    cbv beta. intros ms1 PO1.
    destruct PO1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & Ft & fc1 & junk1 & m1 & -> & MU1 & WM1 & MI1 & FRM1 & FtF & ST1 & SSP1 & LINE1).
    rewrite ?unsigned_lit in MU1, ST1 by lia.
    rewrite (ret_pc_even (addr! (AddrP.f_dsl_vnote_v + 0x24))) by (cbn; lia).
    unfold VSN_N in MU1, LINE1.
    lazymatch type of MU1 with munch _ ?mq _ =>
      pose proof (stdout_file_munch _ m mq _ MUs WMs ltac:(intros a Ha; unfold stdout_addr in Ha; cbn; lia) SOF) as SOF0;
      pose proof (stdout_file_munch _ mq m1 _ MU1 WM1 ltac:(intros a Ha; unfold stdout_addr in Ha; cbn; lia) SOF0) as SOFt;
      transport_after_call psegs mq m1 MU1 WM1 end.
    clear FR VAA SOF SOF0. try clear STWB.
    pose proof (rw_cells_transport psegs _ m m1 _ _ V MUs WMs ltac:(cbn; lia)) as V1. clear V.
    set (o := concat ps) in *. subst r. set (rr := zlength o) in *.
    (* blt rr,0 (never) ; li x11,239 ; mv x12,rr ; bltu rr,239 ; [li x12,239] ->         with x12 = min rr 239 *)
    zstep. br_f Bneg. clear Bneg. zstep. zstep. zstep.
    (* the line band in vnv_tail's two-cell form *)
    assert (KEQ : Z.min (zlength o) (240 - 1) = Z.min rr 239) by (subst rr; f_equal; lia).
    rewrite KEQ in LINE1.
    assert (FEQ : firstn (Z.to_nat (Z.min rr 239)) o = firstn (Z.to_nat 239) o).
    { destruct (Z.le_gt_cases rr 239) as [LE|GT].
      - rewrite Z.min_l by lia. subst rr. unfold zlength. rewrite Nat2Z.id. rewrite firstn_all. symmetry. apply firstn_all2. unfold zlength in LE. lia.
      - rewrite Z.min_r by lia. reflexivity. }
    rewrite FEQ in LINE1.
    assert (LINE2 : rw_cells psegs m1 (sp + -328) ([CB (Z.to_nat (Z.min rr 239)) (zb (firstn (Z.to_nat 239) o))] ++
                      CB (cells_size [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (240 - 1 - Z.min rr 239)) junk1]) (cells_bytes [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (240 - 1 - Z.min rr 239)) junk1]) :: [])).
    { apply rw_cells_merge. cbn [app]. exact LINE1. }
    cbn [cells_size csize cells_bytes cbytes app Nat.add] in LINE2. rewrite app_nil_r in LINE2.
    match type of LINE2 with context [CB ?k (Z_to_bv 8 0 :: junk1)] =>
      replace k with (Z.to_nat (240 - Z.min rr 239)) in LINE2 by lia end.
    assert (TAIL : forall (m2 : word -> option byte) (y11 : word),
      m2 = m1 ->
      evt psegs (implM psegs (if vnote_emitted v (zlength (firstn (Z.to_nat 239) o)) then stdout_fwritex get_so set_so (firstn (Z.to_nat 239) o) else mret tt) st
                   (P_vnote_postf true (firstn (Z.to_nat 239) o) sp gp tp x8 x9 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x1 vA v (zlength (firstn (Z.to_nat 239) o))
                      (vnote_emitted v (zlength (firstn (Z.to_nat 239) o))) lo canary m))
        (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_dsl_vnote_v + 0x24))) (Z_to_bv 64 (sp + -336)) gp tp t0' t1' t2' (Z_to_bv 64 vA) (Z_to_bv 64 1) (Z_to_bv 64 rr) y11 (Z_to_bv 64 (Z.min rr 239)) a3' a4' a5' a6' a7'
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') Ft (Z_to_bv 64 (addr! (AddrP.f_dsl_vnote_v + 0x38))) fc1 None m2 (seg_rom psegs))).
    2:{ destruct (Z.ltb_spec rr 239) as [LT|GE].
        - br_t Bm. clear Bm. rewrite Z.min_l in TAIL by lia. apply TAIL. reflexivity.
        - br_f Bm. clear Bm. zstep. rewrite Z.min_r in TAIL by lia. apply TAIL. reflexivity. }
    intros m2 y11 ->.
    replace (sp + -328) with (sp + -336 + 8) in LINE2 by lia.
    assert (LL : zlength (firstn (Z.to_nat 239) o) = Z.min rr 239).
    { subst rr. unfold zlength. rewrite length_firstn. lia. }
    apply evt_done. rewrite !LL.
    eapply implM_post_evt_sp.
    { eapply (vnv_tail true 1 (sp + -336) vA (Z.min rr 239) rr lo v st canary _ x8 x9) with (lineb := firstn (Z.to_nat 239) o);
        [ right; split; reflexivity | exact LO0 | lia | lia | exact VB | exact V1 | exact WF | lia | lia | reflexivity | exact LR
        | exact LL | apply Forall_firstn'; exact BYc
        | exact FRJ | exact LINE2 | exact FRS | exact ST1
        | exact SOFt | split; [exact GOT| exact GUARD] | split; [exact GOTC| exact CONC] | exact MI1 | exact FRM1 ]. }
    cbv beta. intros [] st2 ms2 PO2.
    destruct PO2 as (t0'' & t1'' & t2'' & a0'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & F2 & fc2 & m3 & -> & FRM2 & MU2 & WM2 & MI2 & ST2 & V2 & SOF2 & SSP2 & SPC2).
    replace (sp + -336 + 272) with (sp + -64) in * by lia.
    rewrite (ret_pc_even (addr! (AddrP.f_dsl_note + 0x3c))) by (cbn; lia).
    (* the shim's epilogue: ld ra,8 ; addi sp,64 ; ret *)
    pose proof (rw_cells_transport psegs _ m1 m3 _ _ FRlo MU2 WM2 ltac:(cbn; lia)) as FRlo3.
    pose proof (rw_cells_transport psegs _ m1 m3 _ _ FRva MU2 WM2 ltac:(cbn; lia)) as FRva3.
    zstep. zstep. zstep.
    (* release the shim frame *)
    assert (FRsh : rw_cells psegs m3 (sp + -64) ([C8 (Z_to_bv 64 (sp + -48)); C8 x1] ++ [C8 x12; C8 x13; C8 x14; C8 x15; C8 x16; C8 x17])).
    { apply (proj2 (rw_cells_app psegs _ _ _ _)). split; [exact FRlo3|]. cbn [cells_size csize Nat.add]. replace (sp + -64 + Z.of_nat 16) with (sp + -48) by lia. exact FRva3. }
    cbn [app] in FRsh.
    assert (FRsh2 : rw_cells psegs m3 (sp + -64) ([] ++ CB (cells_size [C8 (Z_to_bv 64 (sp + -48)); C8 x1; C8 x12; C8 x13; C8 x14; C8 x15; C8 x16; C8 x17])
                                                        (cells_bytes [C8 (Z_to_bv 64 (sp + -48)); C8 x1; C8 x12; C8 x13; C8 x14; C8 x15; C8 x16; C8 x17]) :: [])).
    { apply rw_cells_merge. cbn [app]. rewrite ?app_nil_r. exact FRsh. }
    cbn [app cells_size csize Nat.add] in FRsh2.
    release_frame FRsh2 ST2 sp. replace (sp + -64 + 64) with sp by lia.
    apply evt_done. unfold P_vnote_postf. do 18 eexists.
    split; [reflexivity|]. split; [exact FRM2|].
    split. { eapply munch_trans; [| eapply munch_weaken; [| exact MU2]; unfold sub_fp; cbn [outside]; intros; lia].
             eapply munch_weaken; [| exact MUs]; unfold sub_fp; cbn [outside]; intros; lia. }
    split; [eapply wmono_trans; [exact WMs| exact WM2]|].
    split; [exact MI2|]. split; [exact ST2|]. split; [exact V2|]. split; [exact SOF2|]. split; [exact SSP2| exact SPC2].
  Qed.
End Vnote.
