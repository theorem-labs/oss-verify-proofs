(*                   (api r2          UBSAN pin         , lps         ): D17b/DU/Tr2/Sp/U_vnote.v = w2 D17b/DU/Sp/U_vnote.v
   (the 11-15 UBSan dsl_note / dsl_vnote / dsl_vnote_v walk) on r2,     path. Changes: the 11-15 UBSan frame module
   D17b/DU/Sp/USpFrame (not built for r2) is replaced by D17b/DU/RDriver_iface (built in w2), whose stdout_ptr_cells is the
   same two relro cells: USpFrame's U_GOT_STDOUT / U_STDOUT_PTR / U_RSTDOUT (= AddrU.a_dsl_vnote_v_1 / AddrU.d_stdout /
   AddrU.d___stdout_FILE) are RDriver_iface's PGOT_STDOUT / PSTDOUT_CONST / RSTDOUT (same AddrU names), so the unfolds name
   those. Addresses through w2's r2 AddrU: every step re-checks the r2 UBSan code word by word. *)
(* reloc14 5d7dcdea4d42d1d6b44735aeba51dcd7 *)
(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]










 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
Import -(notations) DslBytes DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr ITree Nodes Decode SysStep MonadX InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg F_syscalls StdioFiles Stdio_kit F_fwrite_so F_fwrite_so_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg F_vsnprintf F_vfprintf Pf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocRep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RDriver_iface.   (*        r2: was D17b.DU.Sp.USpFrame (stdout_ptr_cells) *) From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_fold.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition U_DSL_VNOTE_V : Z := AddrU.f_dsl_vnote_v.
Definition U_DSL_VNOTE : Z := AddrU.f_dsl_vnote.
Definition U_DSL_NOTE : Z := AddrU.f_dsl_note.     (** the arms' fold=1 shim (dsl_report -> dsl_note) *)
Definition U_VSNPRINTF : Z := AddrU.f_vsnprintf.
(** stack below dsl_vnote_v's ENTRY sp the note may use: its frame 272 + vsnprintf's chain (Pf VSN_DEPTH 5856) *)
Definition VNV_DEPTH : Z := 6128.
(** below the shim's caller: + the shim's 64 *)
Definition VNOTE_DEPTH : Z := 6192.
Definition DSL_OUT_MAXZ : Z := 262144.
Definition DSL_LINE_CLIP : Z := 239.

(** V after a note of clipped line [l]: out_bytes always counted, digest folded iff [fold] <> 0, out_written only when emitted *)
Definition vnote_vmc (fold : Z) (v : vmc) (l : list Z) (emitted : bool) : vmc :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_out v (mv_out_bytes v + zlength l) (if emitted then mv_out_written v + zlength l else mv_out_written v)
          (if fold =? 0 then mv_digest v else fnv_fold (mv_digest v) l).

Definition vnote_emitted (v : vmc) (n : Z) : bool := (mv_terse v =? 0) && (mv_out_written v + n <=? DSL_OUT_MAXZ).

(** a consumed [implM] spec returns into more silent code of the caller (= rl's DP/Sp/P_vnote.implM_post_evt_sp) *)
Lemma implM_post_evt_sp : forall {St A} (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M St A) s Q Q' ms,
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

(** the stdout FILE and its buffer (rl StdioFiles RSTDOUT / RSTDOUT_BUF) *)
Definition so_addr (a : Z) : Prop := (AddrU.d___stdout_FILE <= a < AddrU.d___stdout_FILE + 232) \/ ((addr! (AddrU.d_stdout__buf + 0x8)) <= a < (addr! (AddrU.d_stdout__buf + 0x8)) + 1024).

(** chunk transport across a footprint given pointwise *)
Lemma rw_cells_munch_pt : forall W m m' A cs,
  rw_cells psegs m A cs -> munch W m m' -> wmono psegs m m' ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> outside W a) -> rw_cells psegs m' A cs.
Proof.
  intros W m m' A cs [[Hwf HB] HW] MU WM OUT. split; [split; [exact Hwf|]|].
  - destruct HB as (B0 & B1 & B2). rewrite cells_bytes_length in B1, B2 by exact Hwf. split; [exact B0|]. split; [rewrite cells_bytes_length by exact Hwf; exact B1|].
    intros i Hi. rewrite cells_bytes_length in Hi by exact Hwf. rewrite <- (B2 i Hi). unfold mrd.
    rewrite (MU (wa (A + Z.of_nat i))); [reflexivity|]. rewrite wa_unsigned by lia. apply OUT. lia.
  - destruct HW as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi. apply WM. apply W2. exact Hi.
Qed.

Lemma so_file_munch : forall W m m' so, munch W m m' -> wmono psegs m m' -> (forall a, so_addr a -> outside W a) ->
  stdout_file m so -> stdout_file m' so.
Proof.
  intros W m m' so MU WM OUT (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
  exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
  - eapply rw_cells_munch_pt; [exact F1| exact MU| exact WM|]. intros a Ha. apply OUT. left.
    destruct F1 as [[Hwf _] _]. cbn in Ha. lia.
  - eapply rw_cells_munch_pt; [exact F3| exact MU| exact WM|]. intros a Ha. apply OUT. right. cbn in Ha. lia.
Qed.

Lemma map_unsigned_zb : forall l, Forall (fun c => 0 <= c < 256) l -> map bv_unsigned (zb l) = l.
Proof.
  induction l as [|c l IH]; intros FB; [reflexivity|]. inversion FB; subst. cbn. rewrite unsigned_lit8 by lia. f_equal. apply IH. assumption.
Qed.

Lemma set_out_wf : forall v ob ow dg, vmc_wf v -> zu64 ob -> zu64 ow -> zu64 dg -> vmc_wf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_out v ob ow dg).
Proof. intros v ob ow dg WF H1 H2 H3. destruct WF; split; cbn; assumption. Qed.

Section Vnote.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Hypothesis GS : forall s so, get_so (set_so so s) = so.
  Hypothesis SS : forall s so so', set_so so' (set_so so s) = set_so so' s.
  Hypothesis TW : towrite_stmt.

  (** *** the tail of dsl_vnote_v from         (n = min(r, 239) in x9, V in x8, fold in x18; the line holds the rendering):
      V-alignment guard; out_bytes += n; fold; terse / cap tests; out_written += n; fwrite; epilogue (back to ra with s0 s1 s2 restored) *)
  Definition vnv_tail_post (spv : Z) (gp tp s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (ra s0v s1v s2v : word)
      (vA fold : Z) (v : vmc) (l : list Z) (emitted : bool) (lo : Z) (canary : word) (m : word -> option byte)
      : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : word -> option byte),
      ms' = MS (mkR ra (Z_to_bv 64 (spv + 272)) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc'
      /\ munch [(lo, spv + 272); (vA + 144, vA + 168); (AddrU.d___stdout_FILE, AddrU.d___stdout_FILE + 232); ((addr! (AddrU.d_stdout__buf + 0x8)), (addr! (AddrU.d_stdout__buf + 0x8)) + 1024)] m m'
      /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ stk psegs m' lo (spv + 272)
      /\ VAT psegs m' vA (vnote_vmc fold v l emitted)
      /\ stdout_file m' (get_so st')
      /\ ssp_cells m' canary /\ stdout_ptr_cells m'.

  Lemma vnv_tail : forall (spv vA n r fold lo : Z) (v : vmc) (st : St) (canary ra s0v s1v s2v : word) (lineb : list Z) (rest : list byte)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 gp tp x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31 : word),
    let em := vnote_emitted v n in
    GLOBALS_TOP <= lo -> lo + 1088 <= spv -> spv + 272 <= vA -> vA + VSIZE <= 2^47 -> vA mod 8 = 0 ->
    VAT psegs m vA v -> vmc_wf v -> mv_out_bytes v + n < 2^64 -> mv_out_written v + n < 2^64 ->
    n = Z.min r DSL_LINE_CLIP -> 1 <= r < 2^31 -> zlength lineb = n -> Forall (fun c => 0 <= c < 256) lineb -> 0 <= fold < 2^64 ->
    rw_cells psegs m spv [CB (Z.to_nat n) (zb lineb); CB (Z.to_nat (240 - n)) rest] ->
    rw_cells psegs m (spv + 240) [C8 s2v; C8 s1v; C8 s0v; C8 ra] ->
    stk psegs m lo spv ->
    stdout_file m (get_so st) -> ssp_cells m canary -> stdout_ptr_cells m -> mem_inv psegs m -> frm0 fc ->
    implM psegs (if em then stdout_fwritex get_so set_so lineb else mret tt) st
          (vnv_tail_post spv gp tp s3 s4 s5 s6 s7 s8 s9 s10 s11 ra s0v s1v s2v vA fold v lineb em lo canary m)
          (MS (mkR x1 (Z_to_bv 64 spv) gp tp x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 n) (Z_to_bv 64 239) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 fold) s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (Z_to_bv 64 (addr! (AddrU.f_dsl_vnote_v + 0x3c))) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. cbv zeta. intros LO0 LO SEPV VB VA8 V WF B1 B2 EN RB LL BY FR FRL FRS ST SOF SSP SPC MI FRM.
    unfold GLOBALS_TOP, VSIZE in *.
    pose proof (munch_refl [(lo, spv + 272); (vA + 144, vA + 168); (AddrU.d___stdout_FILE, AddrU.d___stdout_FILE + 232); ((addr! (AddrU.d_stdout__buf + 0x8)), (addr! (AddrU.d_stdout__buf + 0x8)) + 1024)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    pose proof (wf_out_bytes v WF) as R1. pose proof (wf_out_written v WF) as R2. pose proof (wf_terse v WF) as R3. pose proof (wf_digest v WF) as R4.
    unfold zu64, zi31 in R1, R2, R3, R4.
    unfold DSL_LINE_CLIP in EN. assert (NB : 1 <= n <= 239) by lia.
    pose proof SPC as SPC0. destruct SPC as [GOTC CONC]. unfold PGOT_STDOUT, PSTDOUT_CONST, MallocRep.wz in GOTC, CONC.
    pose proof SSP as SSP0. destruct SSP as [GOT GUARD]. change psegs with psegs in GOT, GUARD. unfold got_ssp, ssp_guard in GOT, GUARD.
    pose proof (munch_refl [(vA + 144, vA + 168)] m) as MUs. pose proof (wmono_refl psegs m) as WMs.
    (* the common epilogue from        : ld ra ; ld s0 ; ld s1 ; ld s2 ; addi sp,272 ; ret *)
    assert (EPI : forall (m' : word -> option byte) (st' : St) (emitted : bool) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word)
        (F' : bvmap 5 word) (fc' : bv 32) (lc : list cell),
      rw_cells psegs m' spv lc -> rw_cells psegs m' (spv + 240) [C8 s2v; C8 s1v; C8 s0v; C8 ra] -> cells_size lc = 240%nat -> stk psegs m' lo spv ->
      munch [(lo, spv + 272); (vA + 144, vA + 168); (AddrU.d___stdout_FILE, AddrU.d___stdout_FILE + 232); ((addr! (AddrU.d_stdout__buf + 0x8)), (addr! (AddrU.d_stdout__buf + 0x8)) + 1024)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
      VAT psegs m' vA (vnote_vmc fold v lineb emitted) -> stdout_file m' (get_so st') -> ssp_cells m' canary -> stdout_ptr_cells m' -> frm0 fc' ->
      evt psegs (vnv_tail_post spv gp tp s3 s4 s5 s6 s7 s8 s9 s10 s11 ra s0v s1v s2v vA fold v lineb emitted lo canary m tt st')
          (MS (mkR y1 (Z_to_bv 64 spv) gp tp y5 y6 y7 (Z_to_bv 64 vA) (Z_to_bv 64 n) y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 fold)
                   s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31) F' (Z_to_bv 64 (addr! (AddrU.f_dsl_vnote_v + 0x9c))) fc' None m' (seg_rom psegs))).
    { intros m' st' emitted y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 F' fc' lc FRJ' FRS' KL ST' MU' WM' MI' V' SOF' SSP' SPC' FRM'.
      zstep. zstep. zstep. zstep.
      (* release the whole 272-byte frame: line band merged, then the saves appended *)
      assert (FRLm : rw_cells psegs m' spv ([] ++ CB (cells_size lc) (cells_bytes lc) :: [])).
      { apply rw_cells_merge. cbn [app]. rewrite app_nil_r. exact FRJ'. }
      cbn [app] in FRLm. rewrite KL in FRLm.
      assert (FRm : rw_cells psegs m' spv ([CB 240 (cells_bytes lc)] ++ [C8 s2v; C8 s1v; C8 s0v; C8 ra])).
      { apply (proj2 (rw_cells_app psegs _ _ _ _)). split; [exact FRLm|]. cbn [cells_size csize Nat.add].
        replace (spv + Z.of_nat 240) with (spv + 240) by lia. exact FRS'. }
      cbn [app] in FRm.
      release_frame FRm ST' (spv + 272). zstep. zstep.
      apply evt_done. unfold vnv_tail_post. do 18 eexists.
      split; [reflexivity|]. split; [exact FRM'|]. split; [exact MU'|]. split; [exact WM'|]. split; [exact MI'|].
      split; [exact ST'|]. split; [exact V'|]. split; [exact SOF'|]. split; [exact SSP'| exact SPC']. }
    (* the rest of the walk from         (after the optional fold), V as ONE closed chunk holding v1 = out_bytes counted, digest settled *)
    assert (JOIN : forall (m1 : word -> option byte) (y10 y11 y12 y13 y14 y15 y16 y17 : word) (x1' : word),
      let v1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_out v (mv_out_bytes v + n) (mv_out_written v) (if fold =? 0 then mv_digest v else fnv_fold (mv_digest v) lineb) in
      VAT psegs m1 vA v1 ->
      rw_cells psegs m1 spv [CB (Z.to_nat n) (zb lineb); CB (Z.to_nat (240 - n)) rest] ->
      rw_cells psegs m1 (spv + 240) [C8 s2v; C8 s1v; C8 s0v; C8 ra] -> stk psegs m1 lo spv ->
      munch [(vA + 144, vA + 168)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
      ssp_cells m1 canary -> stdout_ptr_cells m1 ->
      evt psegs (fun ms1 => implM psegs (if vnote_emitted v n then stdout_fwritex get_so set_so lineb else mret tt) st
                               (vnv_tail_post spv gp tp s3 s4 s5 s6 s7 s8 s9 s10 s11 ra s0v s1v s2v vA fold v lineb (vnote_emitted v n) lo canary m) ms1)
          (MS (mkR x1' (Z_to_bv 64 spv) gp tp x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 n) y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 fold) s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31) F (Z_to_bv 64 (addr! (AddrU.f_dsl_vnote_v + 0x64))) fc None m1 (seg_rom psegs))).
    2:{ (* the head: andi/bnez V-alignment guard ; ld out_bytes ; add ; sd ; beqz fold *)
      eapply (implM_evt psegs). 2:{ intros ms' H; exact H. } cbv beta.
      vat_open V.
      zstep. zstep. rewrite (land7_mod8 vA) by lia. br_f G0. clear G0.
      zstep. zstep. zstep. zstep.
      destruct (Z.eq_dec fold 0) as [F0|F1].
      - (* no fold *)
        br_t Bf. clear Bf. subst fold. cbn [Z.eqb] in JOIN.
        eapply JOIN; [ vat_close; exact V | exact FRL | exact FRS | exact ST | exact MUs | exact WMs | exact MI
                     | split; [exact GOT| exact GUARD] | split; [exact GOTC| exact CONC] ].
      - (* a1 = line ; a0 = V ; a2 = n ; jal dsl_fold *)
        br_f Bf. clear Bf. replace (fold =? 0) with false in JOIN by (symmetry; apply Z.eqb_neq; exact F1).
        zstep. zstep. zstep. zstep.
        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
          assert (V1 : VAT psegs mx vA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_out v (mv_out_bytes v + n) (mv_out_written v) (mv_digest v))) by (vat_close; exact V);
          assert (SRC : bytes_at psegs mx spv (zb lineb))
            by (pose proof (rw_cells_bytes_at _ _ _ _ FRL) as B; cbn [cells_bytes cbytes] in B; rewrite app_nil_r in B;
                exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) B)));
          clear V
        end.
        assert (WF1 : vmc_wf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_out v (mv_out_bytes v + n) (mv_out_written v) (mv_digest v))) by (apply set_out_wf; [exact WF| | |]; unfold zu64; lia).
        assert (LZB : Z.of_nat (length (zb lineb)) = n) by (rewrite zb_length; unfold zlength in LL; exact LL).
        eapply evt_cut.
        { eapply (dsl_fold_spec vA _ (zb lineb)); [exact V1 | exact WF1 | exact VA8 | lia | unfold VSIZE; lia | exact SRC | lia | exact LZB | exact MI]. }
        cbv beta. intros ms2 PO2.
        destruct PO2 as (z11 & z12 & z13 & z14 & z15 & z16 & z17 & m2 & -> & MU2 & WM2 & MI2 & V2).
        rewrite (ret_pc_even (addr! (AddrU.f_dsl_vnote_v + 0x64))) by (cbn; lia).
        vmcbn_in V2. rewrite (map_unsigned_zb lineb BY) in V2.
        lazymatch type of MU2 with munch _ ?mq _ => transport_after_call psegs mq m2 MU2 WM2 end.
        eapply JOIN; [ exact V2 | exact FRL | exact FRS | exact ST | exact MUs | exact WMs | exact MI2
                     | split; [exact GOT| exact GUARD] | split; [exact GOTC| exact CONC] ]. }
    (* JOIN *)
    intros m1 y10 y11 y12 y13 y14 y15 y16 y17 x1'. cbv zeta. intros V1 FRL1 FRS1 ST1 MU1 WM1 MI1 SSP1 SPC1.
    clear V FRL FRS ST GOT GUARD GOTC CONC SPC0 SSP0.
    pose proof SPC1 as SPC0. destruct SPC1 as [GOTC CONC]. unfold PGOT_STDOUT, PSTDOUT_CONST, MallocRep.wz in GOTC, CONC.
    pose proof SSP1 as SSP0. destruct SSP1 as [GOT GUARD]. change psegs with psegs in GOT, GUARD. unfold got_ssp, ssp_guard in GOT, GUARD.
    assert (KL : cells_size [CB (Z.to_nat n) (zb lineb); CB (Z.to_nat (240 - n)) rest] = 240%nat) by (cbn [cells_size csize]; lia).
    assert (VNV : forall em : bool, vnote_vmc fold v lineb em =
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_out v (mv_out_bytes v + n) (if em then mv_out_written v + n else mv_out_written v) (if fold =? 0 then mv_digest v else fnv_fold (mv_digest v) lineb))
      by (intros em; unfold vnote_vmc; rewrite LL; reflexivity).
    vat_open V1.
    (* lw terse ; bnez -> epilogue *)
    zstep. rewrite (sx32_small (mv_terse v)) by lia. zstep.
    unfold vnote_emitted, DSL_OUT_MAXZ.
    destruct (Z.eq_dec (mv_terse v) 0) as [T0|T1].
    2:{ (* terse: counted, not emitted *)
      br_t Bt. clear Bt. replace (mv_terse v =? 0) with false by (symmetry; apply Z.eqb_neq; exact T1). cbn [andb].
      apply evt_done. apply implM_ret.
      pose proof (so_file_munch _ m m1 _ MU1 WM1 ltac:(intros a Ha; unfold so_addr in Ha; cbn; lia) SOF) as SOF1.
      eapply EPI; [exact FRL1| exact FRS1| exact KL| exact ST1| | exact WM1| exact MI1| | exact SOF1| exact SSP0| exact SPC0| exact FRM].
      - eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia.
      - rewrite VNV. vat_close. exact V1. }
    br_f Bt. clear Bt. replace (mv_terse v =? 0) with true by (symmetry; apply Z.eqb_eq; exact T0). cbn [andb].
    (* ld out_written ; add ; lui 0x40 ;             < ow + n -> epilogue *)
    zstep. zstep. zstep. zstep.
    destruct (Z.leb_spec (mv_out_written v + n) 262144) as [CAPOK|CAPNO].
    2:{ br_t Bc. clear Bc.
      apply evt_done. apply implM_ret.
      pose proof (so_file_munch _ m m1 _ MU1 WM1 ltac:(intros a Ha; unfold so_addr in Ha; cbn; lia) SOF) as SOF1.
      eapply EPI; [exact FRL1| exact FRS1| exact KL| exact ST1| | exact WM1| exact MI1| | exact SOF1| exact SSP0| exact SPC0| exact FRM].
      - eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia.
      - rewrite VNV. vat_close. exact V1. }
    br_f Bc. clear Bc.
    (* auipc ; ld [GOT stdout] ; ld [stdout const] ; sd out_written ; a0 = line ; a1 = 1 ; a2 = n ; jal fwrite *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done.
    lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?mx _) =>
      pose proof (so_file_munch _ m mx _ MU1 WM1 ltac:(intros a Ha; unfold so_addr in Ha; cbn; lia) SOF) as SOF2;
      assert (SRC : bytes_at psegs mx spv (zb lineb))
        by (pose proof (rw_cells_bytes_at _ _ _ _ FRL1) as B; cbn [cells_bytes cbytes] in B; rewrite app_nil_r in B;
            exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) B)))
    end.
    assert (LZB : length (zb lineb) = length lineb) by (unfold zb; apply length_map).
    eapply implM_post_evt_sp.
    { eapply (fwrite_stdout_proof get_so set_so) with (lo := lo) (canary := canary);
        [ exact GS | exact SS | exact TW | exact SOF2
        | rewrite unsigned_lit by lia; exact SRC | exact BY | unfold zlength in *; lia
        | reflexivity | rewrite LL; reflexivity | reflexivity
        | rewrite unsigned_lit by lia; exact ST1 | rewrite unsigned_lit by lia; unfold FWRITE_SO_DEPTH, OUT_DEPTH; lia | unfold GLOBALS_TOP; lia
        | rewrite unsigned_lit by lia; lia | rewrite unsigned_lit by lia; unfold zlength in *; lia
        | rewrite !unsigned_lit by lia; right; lia
        | rewrite unsigned_lit by lia; unfold zlength in *; right; lia
        | rewrite unsigned_lit by lia; unfold zlength in *; right; lia
        | split; [exact GOT| exact GUARD] | exact MI1 ]. }
    cbv beta. intros [] st2 ms2 PO2.
    destruct PO2 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m3 & -> & MU3 & WM3 & MI3 & ST3 & SOF3 & SSP3).
    rewrite unsigned_lit in MU3, ST3 by lia.
    rewrite (ret_pc_even (addr! (AddrU.f_dsl_vnote_v + 0x9c))) by (cbn; lia).
    (* everything above fwrite's sp and outside the FILE/buffer survived the call *)
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      lazymatch type of SRC with bytes_at _ ?mq _ _ =>
      assert (TR : forall A cs, rw_cells psegs mq A cs -> (spv <= A) -> A + Z.of_nat (cells_size cs) <= 2^64 -> rw_cells psegs mx A cs)
        by (intros A0 cs H HA HB; eapply (rw_cells_transport psegs _ mq mx); [exact H| exact MU3| exact WM3| cbn; lia]);
      assert (TRlo : forall A (w : word), rw_cells psegs mq A [C8 w] -> A + 8 <= AddrU.d___stdout_FILE -> rw_cells psegs mx A [C8 w])
        by (intros A0 w H HA; eapply (rw_cells_transport psegs _ mq mx); [exact H| exact MU3| exact WM3| cbn; lia])
      end end.
    eapply EPI; [ apply TR; [exact FRL1| lia| cbn; lia] | apply TR; [exact FRS1| lia| cbn; lia] | exact KL | exact ST3
                | | eapply wmono_trans; [exact WM1| exact WM3] | exact MI3 | | exact SOF3 | exact SSP3
                | split; [apply TRlo; [exact GOTC| unfold PGOT_STDOUT; lia] | apply TRlo; [exact CONC| unfold PSTDOUT_CONST; lia]] | exact FRM ].
    - eapply munch_trans; [eapply munch_weaken; [| exact MU1]; unfold sub_fp; cbn [outside]; intros; lia|].
      eapply munch_weaken; [| exact MU3]. unfold sub_fp; cbn [outside]; intros; lia.
    - rewrite VNV. unfold VAT, vcells, vcells_lo, vcells_hi. vmcbn. apply TR; [| lia| cbn; lia].
      match goal with H : rw_cells psegs _ vA _ |- _ => exact H end.
  Qed.

  (** *** dsl_vnote_v(V, fold, fmt, ap) at        : a0 = &V = vA, a1 = fold, a2 = fmt (a .rodata literal), a3 = ap = VA (the 8-byte
      va cells [slots], above our sp) *)
  Definition vnv_post (sp : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (ra : word)
      (vA fold : Z) (v : vmc) (l : list Z) (emitted : bool) (lo : Z) (canary : word) (m : word -> option byte)
      : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : word -> option byte),
      ms' = MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc'
      /\ munch [(lo, sp); (vA + 144, vA + 168); (AddrU.d___stdout_FILE, AddrU.d___stdout_FILE + 232); ((addr! (AddrU.d_stdout__buf + 0x8)), (addr! (AddrU.d_stdout__buf + 0x8)) + 1024)] m m'
      /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ stk psegs m' lo sp
      /\ VAT psegs m' vA (vnote_vmc fold v l emitted)
      /\ stdout_file m' (get_so st')
      /\ ssp_cells m' canary /\ stdout_ptr_cells m'.

  Lemma dsl_vnote_v_spec : forall (sp vA lo A VA fold : Z) (v : vmc) (st : St) (canary : word) (fmt : list Z) (args : list parg) (line : list Z)
      (slots : list word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31 : word),
    let l := firstn (Z.to_nat DSL_LINE_CLIP) line in let em := vnote_emitted v (zlength l) in
    GLOBALS_TOP <= lo -> lo + VNV_DEPTH <= sp -> sp <= vA -> vA + VSIZE <= 2^47 -> sp mod 16 = 0 -> vA mod 8 = 0 ->
    sp <= VA -> VA + 8 * zlength slots <= 2^64 ->
    VAT psegs m vA v -> vmc_wf v -> mv_out_bytes v + 239 < 2^64 -> mv_out_written v + 239 < 2^64 ->
    fmt_static A fmt = true -> va_area m VA slots -> args_static slots args -> renders fmt args line -> fp_calls (length fmt) fmt args = [] ->
    1 <= zlength line < 2^31 -> Forall (fun c => 0 <= c < 256) line -> 0 <= fold < 2^64 ->
    stk psegs m lo sp -> stdout_file m (get_so st) -> ssp_cells m canary -> stdout_ptr_cells m -> mem_inv psegs m -> frm0 fc ->
    implM psegs (if em then stdout_fwritex get_so set_so l else mret tt) st
          (vnv_post sp gp tp x8 x9 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra vA fold v l em lo canary m)
          (MS (mkR ra (Z_to_bv 64 sp) gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 fold) (Z_to_bv 64 A) (Z_to_bv 64 VA) x14 x15 x16 x17
                   x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (Z_to_bv 64 U_DSL_VNOTE_V) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. cbv zeta. intros LO0 LO SPV VB SP16 VA8 VAlo VAhi V WF B1 B2 FS VAA AS REN FPC LR BY FR ST SOF SSP SPC MI FRM.
    unfold VNV_DEPTH, DSL_LINE_CLIP, GLOBALS_TOP, VSIZE, U_DSL_VNOTE_V in *.
    destruct (renders_elim _ _ _ REN) as (ps & r & PP & CC & ER). subst line.
    unfold va_area in VAA. pose proof (bytes_at_bound _ _ _ _ VAA) as VAB. rewrite u64s_length in VAB.
    assert (LSW : 0 <= zlength slots) by (unfold zlength; lia).
    pose proof (munch_refl [(lo, sp); (vA + 144, vA + 168); (AddrU.d___stdout_FILE, AddrU.d___stdout_FILE + 232); ((addr! (AddrU.d_stdout__buf + 0x8)), (addr! (AddrU.d_stdout__buf + 0x8)) + 1024)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    pose proof (munch_refl [(lo, sp)] m) as MUs. pose proof (wmono_refl psegs m) as WMs.
    pose proof SSP as SSP0. destruct SSP as [GOT GUARD]. change psegs with psegs in GOT, GUARD. unfold got_ssp, ssp_guard in GOT, GUARD.
    pose proof SPC as SPC0. destruct SPC as [GOTC CONC]. unfold PGOT_STDOUT, PSTDOUT_CONST, MallocRep.wz in GOTC, CONC.
    eapply (implM_evt psegs). 2:{ intros ms' H; exact H. } cbv beta.
    (* addi sp,-272 ; sd ra,264 ; sd s0,256 ; sd s1,248 ; sd s2,240 ; mv s2,a1 ; mv s0,a0 ; a0 = sp ; a1 = 240 ; jal vsnprintf *)
    zstep. carve_frame 272%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    lazymatch goal with FR0 : rw_cells psegs mx (sp + -272) (CB 240 ?jj :: ?saves) |- _ =>
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) FR0) as [DSTC FRS]; cbn [cells_size csize Nat.add] in FRS; clear FR0
    end end.
    replace (sp + -272 + Z.of_nat 240) with (sp + -272 + 240) in FRS by lia.
    (* the call *)
    eapply evt_cut.
    { eapply (vsnprintf_c_proof _ (Z_to_bv 64 (sp + -272))) with (lo := lo) (canary := canary) (slots := slots);
        rewrite ?unsigned_lit by lia;
        [ reflexivity | reflexivity | reflexivity | reflexivity
        | exact DSTC | exact FS | exact VAA | exact AS | exact PP | exact FPC
        | exact ST | unfold VSN_DEPTH; lia | unfold GLOBALS_TOP; lia
        | split; [exact GOT| exact GUARD] | assumption | exact FRM
        | unfold VSN_N; lia | unfold VSN_N; lia | lia | lia
        | left; unfold VSN_N; lia ]. }
    cbv beta. intros ms1 PO1.
    destruct PO1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & Ft & fc1 & junk1 & mA & -> & MU1 & WM1 & MI1 & FRM1 & FtF & ST1 & SSP1 & LINE1).
    rewrite ?unsigned_lit in MU1, ST1 by lia.
    rewrite (ret_pc_even (addr! (AddrU.f_dsl_vnote_v + 0x28))) by (cbn; lia).
    unfold VSN_N in MU1, LINE1.
    lazymatch type of MU1 with munch _ ?mq _ =>
      pose proof (so_file_munch _ m mq _ MUs WMs ltac:(intros a Ha; unfold so_addr in Ha; cbn; lia) SOF) as SOF0;
      pose proof (so_file_munch _ mq mA _ MU1 WM1 ltac:(intros a Ha; unfold so_addr in Ha; cbn; lia) SOF0) as SOFt;
      transport_after_call psegs mq mA MU1 WM1 end.
    clear VAA SOF SOF0.
    pose proof (rw_cells_transport psegs _ m mA _ _ V MUs WMs ltac:(cbn; lia)) as V1. clear V.
    set (o := concat ps) in *. subst r. set (rr := zlength o) in *.
    (* blt rr,0 (never) ; mv s1,rr ; li a0,239 ; bltu rr,239 ; [li s1,239] ->         with s1 = min rr 239 *)
    zstep. br_f Bneg. clear Bneg. zstep. zstep. zstep.
    (* the line band in vnv_tail's two-cell form *)
    assert (KEQ : Z.min (zlength o) (240 - 1) = Z.min rr 239) by (subst rr; f_equal; lia).
    rewrite KEQ in LINE1.
    assert (FEQ : firstn (Z.to_nat (Z.min rr 239)) o = firstn (Z.to_nat 239) o).
    { destruct (Z.le_gt_cases rr 239) as [LE|GT].
      - rewrite Z.min_l by lia. subst rr. unfold zlength. rewrite Nat2Z.id. rewrite firstn_all. symmetry. apply firstn_all2. unfold zlength in LE. lia.
      - rewrite Z.min_r by lia. reflexivity. }
    rewrite FEQ in LINE1.
    assert (LINE2 : rw_cells psegs mA (sp + -272) ([CB (Z.to_nat (Z.min rr 239)) (zb (firstn (Z.to_nat 239) o))] ++
                      CB (cells_size [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (240 - 1 - Z.min rr 239)) junk1]) (cells_bytes [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (240 - 1 - Z.min rr 239)) junk1]) :: [])).
    { apply rw_cells_merge. cbn [app]. exact LINE1. }
    cbn [cells_size csize cells_bytes cbytes app Nat.add] in LINE2. rewrite app_nil_r in LINE2.
    match type of LINE2 with context [CB ?k (Z_to_bv 8 0 :: junk1)] =>
      replace k with (Z.to_nat (240 - Z.min rr 239)) in LINE2 by lia end.
    assert (LL : zlength (firstn (Z.to_nat 239) o) = Z.min rr 239).
    { subst rr. unfold zlength. rewrite length_firstn. lia. }
    assert (TAIL :
      evt psegs (fun ms2 => implM psegs (if vnote_emitted v (zlength (firstn (Z.to_nat 239) o)) then stdout_fwritex get_so set_so (firstn (Z.to_nat 239) o) else mret tt) st
                   (vnv_post sp gp tp x8 x9 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra vA fold v (firstn (Z.to_nat 239) o)
                      (vnote_emitted v (zlength (firstn (Z.to_nat 239) o))) lo canary m) ms2)
        (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_dsl_vnote_v + 0x28))) (Z_to_bv 64 (sp + -272)) gp tp t0' t1' t2' (Z_to_bv 64 vA) (Z_to_bv 64 (Z.min rr 239)) (Z_to_bv 64 239) a1' a2' a3' a4' a5' a6' a7'
                 (Z_to_bv 64 fold) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') Ft (Z_to_bv 64 (addr! (AddrU.f_dsl_vnote_v + 0x3c))) fc1 None mA (seg_rom psegs))).
    2:{ destruct (Z.ltb_spec rr 239) as [LT|GE].
        - br_t Bm. clear Bm. rewrite Z.min_l in TAIL by lia. apply TAIL.
        - br_f Bm. clear Bm. zstep. rewrite Z.min_r in TAIL by lia. apply TAIL. }
    apply evt_done. rewrite !LL.
    eapply implM_post_evt_sp.
    { eapply (vnv_tail (sp + -272) vA (Z.min rr 239) rr fold lo v st canary ra x8 x9 x18) with (lineb := firstn (Z.to_nat 239) o);
        [ unfold GLOBALS_TOP; exact LO0 | lia | lia | unfold VSIZE; lia | exact VA8 | exact V1 | exact WF | lia | lia | unfold DSL_LINE_CLIP; reflexivity | exact LR
        | exact LL | apply Forall_firstn'; exact BY | exact FR
        | exact LINE2 | exact FRS | exact ST1
        | exact SOFt | split; [exact GOT| exact GUARD] | split; [exact GOTC| exact CONC] | exact MI1 | exact FRM1 ]. }
    cbv beta. intros [] st2 ms2 PO2.
    destruct PO2 as (t0'' & t1'' & t2'' & a0'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & F2 & fc2 & mB & -> & FRM2 & MU2 & WM2 & MI2 & ST2 & V2 & SOF2 & SSP2 & SPC2).
    replace (sp + -272 + 272) with sp in * by lia.
    apply evt_done. unfold vnv_post. do 18 eexists.
    split; [reflexivity|]. split; [exact FRM2|].
    split. { eapply munch_trans; [| eapply munch_weaken; [| exact MU2]; unfold sub_fp; cbn [outside]; intros; lia].
             eapply munch_weaken; [| exact MUs]; unfold sub_fp; cbn [outside]; intros; lia. }
    split; [eapply wmono_trans; [exact WMs| exact WM2]|].
    split; [exact MI2|]. split; [exact ST2|]. split; [exact V2|]. split; [exact SOF2|]. split; [exact SSP2| exact SPC2].
  Qed.

  (** *** dsl_vnote(V, fmt, a2, ..., a7, stack words) at U_DSL_VNOTE from its callers: a0 = &V = vA, a1 = fmt (a .rodata literal),
      a2..a7 and [stw] (the caller's outgoing stack words at its sp) = the conversion arguments; fold = 0 *)
  Lemma dsl_vnote_spec : forall (sp vA lo A : Z) (v : vmc) (st : St) (canary : word) (fmt : list Z) (args : list parg) (line : list Z)
      (stw : list word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 gp tp x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31 : word),
    let l := firstn (Z.to_nat DSL_LINE_CLIP) line in let em := vnote_emitted v (zlength l) in
    GLOBALS_TOP <= lo -> lo + VNOTE_DEPTH <= sp -> sp + 8 * zlength stw <= vA -> vA + VSIZE <= 2^47 -> sp mod 16 = 0 -> vA mod 8 = 0 ->
    VAT psegs m vA v -> vmc_wf v -> mv_out_bytes v + 239 < 2^64 -> mv_out_written v + 239 < 2^64 ->
    fmt_static A fmt = true -> args_static ([x12; x13; x14; x15; x16; x17] ++ stw) args -> renders fmt args line -> fp_calls (length fmt) fmt args = [] ->
    1 <= zlength line < 2^31 -> Forall (fun c => 0 <= c < 256) line ->
    bytes_at psegs m sp (u64s stw) ->
    stk psegs m lo sp -> stdout_file m (get_so st) -> ssp_cells m canary -> stdout_ptr_cells m -> mem_inv psegs m -> frm0 fc ->
    implM psegs (if em then stdout_fwritex get_so set_so l else mret tt) st
          (vnv_post sp gp tp x8 x9 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 x1 vA 0 v l em lo canary m)
          (MS (mkR x1 (Z_to_bv 64 sp) gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 A) x12 x13 x14 x15 x16 x17
                   x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (Z_to_bv 64 U_DSL_VNOTE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. cbv zeta. intros LO0 LO STW VB SP16 VA8 V WF B1 B2 FS AS REN FPC LR BY STWB ST SOF SSP SPC MI FRM.
    unfold VNOTE_DEPTH, GLOBALS_TOP, VSIZE in *.
    assert (LSW : 0 <= zlength stw) by (unfold zlength; lia).
    pose proof (bytes_at_bound _ _ _ _ STWB) as STB. rewrite u64s_length in STB.
    pose proof (munch_refl [(lo, sp)] m) as MUs. pose proof (wmono_refl psegs m) as WMs.
    pose proof SSP as SSP0. destruct SSP as [GOT GUARD]. change psegs with psegs in GOT, GUARD. unfold got_ssp, ssp_guard in GOT, GUARD.
    pose proof SPC as SPC0. destruct SPC as [GOTC CONC]. unfold PGOT_STDOUT, PSTDOUT_CONST, MallocRep.wz in GOTC, CONC.
    eapply (implM_evt psegs). 2:{ intros ms' H; exact H. } cbv beta.
    (* addi sp,-64 ; sd ra,8 ; mv x5,a1 ; sd a6,48 ; sd a7,56 ; sd a2,16 ; sd a3,24 ; sd a4,32 ; sd a5,40 ; addi a1=sp+16 ; sd a1,0 ;
       [li a1 / addi a3 in either order] ; mv a2,x5 ; jal dsl_vnote_v *)
    zstep. carve_frame 64%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    lazymatch goal with FR0 : rw_cells psegs mx (sp + -64) (C8 ?w0 :: C8 x1 :: ?vas) |- _ =>
      pose proof (proj1 (rw_cells_app psegs _ _ [_; _] _) FR0) as [FRlo FRva]; cbn [cells_size csize Nat.add] in FRva;
      pose proof (so_file_munch _ m mx _ MUs WMs ltac:(intros a Ha; unfold so_addr in Ha; cbn; lia) SOF) as SOF0;
      pose proof (rw_cells_transport psegs _ m mx _ _ V MUs WMs ltac:(cbn; lia)) as V0;
      assert (VAA : va_area mx (sp + -48) ([x12; x13; x14; x15; x16; x17] ++ stw))
    end end.
    { unfold va_area. rewrite u64s_app. apply (proj2 (bytes_at_app _ _ _ _ _)). split.
      - pose proof (rw_cells_bytes_at _ _ _ _ FRva) as B. cbn [cells_bytes cbytes u64s app] in B |- *. rewrite ?app_nil_r in B |- *.
        replace (sp + -64 + Z.of_nat 16) with (sp + -48) in B by lia. exact B.
      - cbn [u64s length app Nat.add]. rewrite ?length_app, ?length_le8. cbn. replace (sp + -48 + 48) with sp by lia. exact STWB. }
    clear V SOF.
    apply evt_done.
    eapply implM_post_evt_sp.
    { eapply (dsl_vnote_v_spec (sp + -64) vA lo A (sp + -48) 0 v st canary fmt args line ([x12; x13; x14; x15; x16; x17] ++ stw));
        [ unfold GLOBALS_TOP; exact LO0 | unfold VNV_DEPTH; lia | lia | unfold VSIZE; lia
        | replace (sp + -64) with (sp + (-4) * 16) by lia; rewrite Z_mod_plus_full; exact SP16 | exact VA8 | lia
        | unfold zlength in *; rewrite length_app; cbn [length Nat.add]; lia
        | exact V0 | exact WF | exact B1 | exact B2 | exact FS | exact VAA | exact AS | exact REN | exact FPC | exact LR | exact BY | lia
        | assumption | exact SOF0 | split; [exact GOT| exact GUARD] | split; [exact GOTC| exact CONC] | assumption | exact FRM ]. }
    cbv beta. intros [] st2 ms2 PO2.
    destruct PO2 as (t0'' & t1'' & t2'' & a0'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & F2 & fc2 & mB & -> & FRM2 & MU2 & WM2 & MI2 & ST2 & V2 & SOF2 & SSP2 & SPC2).
    rewrite (ret_pc_even (addr! (AddrU.f_dsl_vnote + 0x3c))) by (cbn; lia).
    (* the shim's epilogue: ld ra,8 ; addi sp,64 ; ret *)
    lazymatch type of FRlo with rw_cells _ ?mq _ _ =>
      pose proof (rw_cells_transport psegs _ mq mB _ _ FRlo MU2 WM2 ltac:(cbn; lia)) as FRlo3;
      pose proof (rw_cells_transport psegs _ mq mB _ _ FRva MU2 WM2 ltac:(cbn; lia)) as FRva3 end.
    zstep. zstep.
    (* release the shim frame *)
    assert (FRsh : rw_cells psegs mB (sp + -64) ([C8 (Z_to_bv 64 (sp + -48)); C8 x1] ++ [C8 x12; C8 x13; C8 x14; C8 x15; C8 x16; C8 x17])).
    { apply (proj2 (rw_cells_app psegs _ _ _ _)). split; [exact FRlo3|]. cbn [cells_size csize Nat.add]. exact FRva3. }
    cbn [app] in FRsh.
    assert (FRsh2 : rw_cells psegs mB (sp + -64) ([] ++ CB (cells_size [C8 (Z_to_bv 64 (sp + -48)); C8 x1; C8 x12; C8 x13; C8 x14; C8 x15; C8 x16; C8 x17])
                                                        (cells_bytes [C8 (Z_to_bv 64 (sp + -48)); C8 x1; C8 x12; C8 x13; C8 x14; C8 x15; C8 x16; C8 x17]) :: [])).
    { apply rw_cells_merge. cbn [app]. rewrite ?app_nil_r. exact FRsh. }
    cbn [app cells_size csize Nat.add] in FRsh2.
    release_frame FRsh2 ST2 sp. replace (sp + -64 + 64) with sp by lia.
    zstep.
    apply evt_done. unfold vnv_post. do 18 eexists.
    split; [reflexivity|]. split; [exact FRM2|].
    split. { eapply munch_trans; [| eapply munch_weaken; [| exact MU2]; unfold sub_fp; cbn [outside]; intros; lia].
             eapply munch_weaken; [| exact MUs]; unfold sub_fp; cbn [outside]; intros; lia. }
    split; [eapply wmono_trans; [exact WMs| exact WM2]|].
    split; [exact MI2|]. split; [exact ST2|]. split; [exact V2|]. split; [exact SOF2|]. split; [exact SSP2| exact SPC2].
  Qed.
  (** *** dsl_note(V, fmt, a2, ..., a7, stack words) at U_DSL_NOTE from its callers: a0 = &V = vA, a1 = fmt (a .rodata literal),
      a2..a7 and [stw] (the caller's outgoing stack words at its sp) = the conversion arguments; fold = 1 (the arms' dsl_report path) *)
  Lemma dsl_note_spec : forall (sp vA lo A : Z) (v : vmc) (st : St) (canary : word) (fmt : list Z) (args : list parg) (line : list Z)
      (stw : list word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 gp tp x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31 : word),
    let l := firstn (Z.to_nat DSL_LINE_CLIP) line in let em := vnote_emitted v (zlength l) in
    GLOBALS_TOP <= lo -> lo + VNOTE_DEPTH <= sp -> sp + 8 * zlength stw <= vA -> vA + VSIZE <= 2^47 -> sp mod 16 = 0 -> vA mod 8 = 0 ->
    VAT psegs m vA v -> vmc_wf v -> mv_out_bytes v + 239 < 2^64 -> mv_out_written v + 239 < 2^64 ->
    fmt_static A fmt = true -> args_static ([x12; x13; x14; x15; x16; x17] ++ stw) args -> renders fmt args line -> fp_calls (length fmt) fmt args = [] ->
    1 <= zlength line < 2^31 -> Forall (fun c => 0 <= c < 256) line ->
    bytes_at psegs m sp (u64s stw) ->
    stk psegs m lo sp -> stdout_file m (get_so st) -> ssp_cells m canary -> stdout_ptr_cells m -> mem_inv psegs m -> frm0 fc ->
    implM psegs (if em then stdout_fwritex get_so set_so l else mret tt) st
          (vnv_post sp gp tp x8 x9 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 x1 vA 1 v l em lo canary m)
          (MS (mkR x1 (Z_to_bv 64 sp) gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 A) x12 x13 x14 x15 x16 x17
                   x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (Z_to_bv 64 U_DSL_NOTE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. cbv zeta. intros LO0 LO STW VB SP16 VA8 V WF B1 B2 FS AS REN FPC LR BY STWB ST SOF SSP SPC MI FRM.
    unfold VNOTE_DEPTH, GLOBALS_TOP, VSIZE in *.
    assert (LSW : 0 <= zlength stw) by (unfold zlength; lia).
    pose proof (bytes_at_bound _ _ _ _ STWB) as STB. rewrite u64s_length in STB.
    pose proof (munch_refl [(lo, sp)] m) as MUs. pose proof (wmono_refl psegs m) as WMs.
    pose proof SSP as SSP0. destruct SSP as [GOT GUARD]. change psegs with psegs in GOT, GUARD. unfold got_ssp, ssp_guard in GOT, GUARD.
    pose proof SPC as SPC0. destruct SPC as [GOTC CONC]. unfold PGOT_STDOUT, PSTDOUT_CONST, MallocRep.wz in GOTC, CONC.
    eapply (implM_evt psegs). 2:{ intros ms' H; exact H. } cbv beta.
    (* addi sp,-64 ; sd ra,8 ; mv x5,a1 ; sd a6,48 ; sd a7,56 ; sd a2,16 ; sd a3,24 ; sd a4,32 ; sd a5,40 ; addi a1=sp+16 ; sd a1,0 ;
       [li a1 / addi a3 in either order] ; mv a2,x5 ; jal dsl_vnote_v *)
    zstep. carve_frame 64%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    lazymatch goal with FR0 : rw_cells psegs mx (sp + -64) (C8 ?w0 :: C8 x1 :: ?vas) |- _ =>
      pose proof (proj1 (rw_cells_app psegs _ _ [_; _] _) FR0) as [FRlo FRva]; cbn [cells_size csize Nat.add] in FRva;
      pose proof (so_file_munch _ m mx _ MUs WMs ltac:(intros a Ha; unfold so_addr in Ha; cbn; lia) SOF) as SOF0;
      pose proof (rw_cells_transport psegs _ m mx _ _ V MUs WMs ltac:(cbn; lia)) as V0;
      assert (VAA : va_area mx (sp + -48) ([x12; x13; x14; x15; x16; x17] ++ stw))
    end end.
    { unfold va_area. rewrite u64s_app. apply (proj2 (bytes_at_app _ _ _ _ _)). split.
      - pose proof (rw_cells_bytes_at _ _ _ _ FRva) as B. cbn [cells_bytes cbytes u64s app] in B |- *. rewrite ?app_nil_r in B |- *.
        replace (sp + -64 + Z.of_nat 16) with (sp + -48) in B by lia. exact B.
      - cbn [u64s length app Nat.add]. rewrite ?length_app, ?length_le8. cbn. replace (sp + -48 + 48) with sp by lia. exact STWB. }
    clear V SOF.
    apply evt_done.
    eapply implM_post_evt_sp.
    { eapply (dsl_vnote_v_spec (sp + -64) vA lo A (sp + -48) 1 v st canary fmt args line ([x12; x13; x14; x15; x16; x17] ++ stw));
        [ unfold GLOBALS_TOP; exact LO0 | unfold VNV_DEPTH; lia | lia | unfold VSIZE; lia
        | replace (sp + -64) with (sp + (-4) * 16) by lia; rewrite Z_mod_plus_full; exact SP16 | exact VA8 | lia
        | unfold zlength in *; rewrite length_app; cbn [length Nat.add]; lia
        | exact V0 | exact WF | exact B1 | exact B2 | exact FS | exact VAA | exact AS | exact REN | exact FPC | exact LR | exact BY | lia
        | assumption | exact SOF0 | split; [exact GOT| exact GUARD] | split; [exact GOTC| exact CONC] | assumption | exact FRM ]. }
    cbv beta. intros [] st2 ms2 PO2.
    destruct PO2 as (t0'' & t1'' & t2'' & a0'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & F2 & fc2 & mB & -> & FRM2 & MU2 & WM2 & MI2 & ST2 & V2 & SOF2 & SSP2 & SPC2).
    rewrite (ret_pc_even (addr! (AddrU.f_dsl_note + 0x3c))) by (cbn; lia).
    (* the shim's epilogue: ld ra,8 ; addi sp,64 ; ret *)
    lazymatch type of FRlo with rw_cells _ ?mq _ _ =>
      pose proof (rw_cells_transport psegs _ mq mB _ _ FRlo MU2 WM2 ltac:(cbn; lia)) as FRlo3;
      pose proof (rw_cells_transport psegs _ mq mB _ _ FRva MU2 WM2 ltac:(cbn; lia)) as FRva3 end.
    zstep. zstep.
    (* release the shim frame *)
    assert (FRsh : rw_cells psegs mB (sp + -64) ([C8 (Z_to_bv 64 (sp + -48)); C8 x1] ++ [C8 x12; C8 x13; C8 x14; C8 x15; C8 x16; C8 x17])).
    { apply (proj2 (rw_cells_app psegs _ _ _ _)). split; [exact FRlo3|]. cbn [cells_size csize Nat.add]. exact FRva3. }
    cbn [app] in FRsh.
    assert (FRsh2 : rw_cells psegs mB (sp + -64) ([] ++ CB (cells_size [C8 (Z_to_bv 64 (sp + -48)); C8 x1; C8 x12; C8 x13; C8 x14; C8 x15; C8 x16; C8 x17])
                                                        (cells_bytes [C8 (Z_to_bv 64 (sp + -48)); C8 x1; C8 x12; C8 x13; C8 x14; C8 x15; C8 x16; C8 x17]) :: [])).
    { apply rw_cells_merge. cbn [app]. rewrite ?app_nil_r. exact FRsh. }
    cbn [app cells_size csize Nat.add] in FRsh2.
    release_frame FRsh2 ST2 sp. replace (sp + -64 + 64) with sp by lia.
    zstep.
    apply evt_done. unfold vnv_post. do 18 eexists.
    split; [reflexivity|]. split; [exact FRM2|].
    split. { eapply munch_trans; [| eapply munch_weaken; [| exact MU2]; unfold sub_fp; cbn [outside]; intros; lia].
             eapply munch_weaken; [| exact MUs]; unfold sub_fp; cbn [outside]; intros; lia. }
    split; [eapply wmono_trans; [exact WMs| exact WM2]|].
    split; [exact MI2|]. split; [exact ST2|]. split; [exact V2|]. split; [exact SOF2|]. split; [exact SSP2| exact SPC2].
  Qed.
End Vnote.
