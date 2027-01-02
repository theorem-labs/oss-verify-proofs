(*                        re-pointed at the r2 diag statement D17b/DU/Pf/F_diag_r2 (                     ). *)
(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [lane P, fl] edited in place by                             (derived from                            ) (choice program + leaks; see its header). *)
(* [    port, ctx20; fl:                              ] driver edits by                                   n4 (atexit block,                , bad_return 78, __cxa_finalize defined): see its header. *)
(* [comment removed for export]



 *)
From Stdlib Require Import ZArith List Lia Bool Permutation Strings.String.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import DrvAgree Startup_kit STRW_tac F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_fmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg F_syscalls F_memcpy StdioFiles Startup Exit Stdio_iface Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require Import F_diag_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks MallocTree MallocHINV Malloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RMallocRep RMallocTree RMalloc_iface RDriver_iface RDriver_facts RDriver_kit RDriver_ctx RF_main_A RF_main_B1 RF_main_B2 RF_main_B3 RF_main_B4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim STree Malloc Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep DriverD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac ua := idtac.
Ltac rpc := apply ret_pc_even; [lia| reflexivity].

Section CANSEC1. Context {rc : runConstT} {rl : runLaunchT}.
Lemma byte_range : forall b : byte, 0 <= bv_unsigned b < 256.
Proof. intros b. pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R. lia. Qed.

(** [lb]: the sign-extended byte *)
Definition sx8 (c : Z) : Z := if c <? 128 then c else c - 256.
Lemma signed_byte : forall b : byte, bv_signed b = sx8 (bv_unsigned b).
Proof.
  intros b. pose proof (byte_range b) as R. unfold bv_signed, sx8. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  cbn -[bv_unsigned Z.modulo Z.add Z.sub Z.ltb Z.mul]. change (2 ^ 8 / 2) with 128. change (2 ^ 8) with 256.
  destruct (Z.ltb_spec (bv_unsigned b) 128).
  - rewrite Z.mod_small; lia.
  - replace (bv_unsigned b + 128) with ((bv_unsigned b - 128) + 1 * 256) by lia. rewrite Z_mod_plus_full. rewrite Z.mod_small; lia.
Qed.

Lemma list6 : forall (l : list byte), (6 <= length l)%nat -> exists d0 d1 d2 d3 d4 d5 r, l = d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: r.
Proof.
  intros l H. destruct l as [|d0 [|d1 [|d2 [|d3 [|d4 [|d5 r]]]]]]; cbn in H; try lia. do 7 eexists. reflexivity.
Qed.
Lemma skipn4 : forall (l : list byte) n, (n + 4 <= length l)%nat -> exists q0 q1 q2 q3 r, skipn n l = q0 :: q1 :: q2 :: q3 :: r.
Proof.
  intros l n H. pose proof (length_skipn n l) as L.
  destruct (skipn n l) as [|q0 [|q1 [|q2 [|q3 r]]]]; cbn in L; try lia. do 5 eexists. reflexivity.
Qed.
Lemma land15_mod : forall x, Z.land x 32767 = x mod 32768.
Proof. intros. change 32767 with (Z.ones 15). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma land_shiftl_small : forall a b k, 0 <= k -> 0 <= a < 2^k -> Z.land (Z.shiftl b k) a = 0.
Proof.
  intros a b k Hk Ha. rewrite Z.shiftl_mul_pow2 by lia.
  replace a with (Z.land a (Z.ones k)) by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite (Z.land_comm a), Z.land_assoc, Z.land_ones by lia. rewrite Z_mod_mult. apply Z.land_0_l.
Qed.
Lemma lor_shiftl_add : forall a b k, 0 <= k -> 0 <= a < 2^k -> Z.lor (Z.shiftl b k) a = a + b * 2^k.
Proof.
  intros a b k Hk Ha. rewrite <- Z.lxor_lor by (apply land_shiftl_small; lia).
  rewrite <- Z.add_nocarry_lxor by (apply land_shiftl_small; lia). rewrite Z.shiftl_mul_pow2 by lia. lia.
Qed.
Lemma lor_mul_add : forall a b k, 0 <= k -> 0 <= a < 2^k -> Z.lor (b * 2^k) a = a + b * 2^k.
Proof. intros a b k Hk Ha. rewrite <- Z.shiftl_mul_pow2 by lia. rewrite lor_shiftl_add by lia. rewrite Z.shiftl_mul_pow2 by lia. reflexivity. Qed.
Lemma le16_cons : forall d0 d1 (r : list byte), le16 (map bv_unsigned (d0 :: d1 :: r)) = bv_unsigned d0 + bv_unsigned d1 * 256.
Proof. intros. reflexivity. Qed.
Lemma le32_cons : forall q0 q1 q2 q3 (r : list byte),
  le32 (map bv_unsigned (q0 :: q1 :: q2 :: q3 :: r)) = bv_unsigned q0 + bv_unsigned q1 * 256 + bv_unsigned q2 * 65536 + bv_unsigned q3 * 16777216.
Proof. intros. reflexivity. Qed.
Lemma znth2_cons : forall d0 d1 d2 (r : list byte), znth (map bv_unsigned (d0 :: d1 :: d2 :: r)) 2 = bv_unsigned d2.
Proof. intros. reflexivity. Qed.
(** the count-mode flag: bit 15 of the config word = bit 7 of its second byte *)
Lemma testbit15 : forall c0 c1, 0 <= c0 < 256 -> 0 <= c1 < 256 -> Z.testbit (c0 + c1 * 256) 15 = (128 <=? c1).
Proof.
  intros c0 c1 H0 H1. rewrite Z.testbit_eqb by lia. change (2 ^ 15) with 32768.
  replace ((c0 + c1 * 256) / 32768) with (c1 / 128) by (Z.div_mod_to_equations; nia).
  destruct (Z.leb_spec 128 c1).
  - replace (c1 / 128) with 1 by (Z.div_mod_to_equations; nia). reflexivity.
  - replace (c1 / 128) with 0 by (Z.div_mod_to_equations; nia). reflexivity.
Qed.

(** the config_len decode: [lb d1; slli 57; srli 49; or d0] = cw & 0x7fff *)
Lemma cfg15_Z : forall u0 u1, 0 <= u0 < 256 -> 0 <= u1 < 256 ->
  Z.lor (Z.shiftr (Z.land (Z.shiftl ((sx8 u1) mod 2^64) 57) 18446744073709551615) 49) u0 = Z.land (u0 + u1 * 256) 32767.
Proof.
  intros u0 u1 H0 H1.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.shiftr_div_pow2 by lia.
  rewrite land15_mod.
  assert (E : (sx8 u1 mod 2 ^ 64 * 2 ^ 57) mod 2 ^ 64 / 2 ^ 49 = (u1 mod 128) * 2^8).
  { unfold sx8. destruct (Z.ltb_spec u1 128).
    - rewrite (Z.mod_small u1) by lia. rewrite (Z.mod_small u1) by lia.
      rewrite Z.mod_small by (split; [lia|]; change (2^64) with (2^7 * 2^57); apply Z.mul_lt_mono_pos_r; lia).
      change (2^57) with (2^49 * 2^8). rewrite Z.mul_assoc, (Z.mul_comm u1), <- Z.mul_assoc. rewrite Z.mul_comm.
      rewrite Z.div_mul by lia. lia.
    - replace ((u1 - 256) mod 2^64) with (2^64 - 256 + u1) by (Z.div_mod_to_equations; nia).
      replace ((2 ^ 64 - 256 + u1) * 2 ^ 57) with ((u1 - 128) * 2^57 + (2^57 - 1) * 2^64) by lia.
      rewrite Z.mod_add by lia. rewrite Z.mod_small by lia.
      replace (u1 mod 128) with (u1 - 128) by (Z.div_mod_to_equations; lia).
      change (2^57) with (2^8 * 2^49). rewrite Z.mul_assoc. rewrite Z.div_mul by lia. reflexivity. }
  rewrite E. rewrite lor_mul_add by lia. Z.div_mod_to_equations. lia.
Qed.

(** the bitmap decode: [lbu x4; slli 8 / slli 16 / slliw 24; or; or] taken mod 2^32 = le32 ([DSL]: needed again — target_alloc_init arms the
    schedule with it; the slliw sign-extends, so the REGISTER holds le32 + (2^64 - 2^32) when the top byte is >= 128) *)
Lemma bm_low32 : forall u0 u1 u2 u3, 0 <= u0 < 256 -> 0 <= u1 < 256 -> 0 <= u2 < 256 -> 0 <= u3 < 256 ->
  (Z.lor (Z.lor (Z.shiftl u1 8) u0) (Z.lor (Z.shiftl u2 16) (Z.land (bv_swrap 32 (Z.shiftl u3 24)) 18446744073709551615))) mod 2^64 mod 2^32
  = u0 + u1 * 256 + u2 * 65536 + u3 * 16777216.
Proof.
  intros u0 u1 u2 u3 H0 H1 H2 H3.
  rewrite (lor_shiftl_add u0 u1 8) by lia.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  assert (SW : bv_swrap 32 (Z.shiftl u3 24) = u3 * 2^24 \/ bv_swrap 32 (Z.shiftl u3 24) = u3 * 2^24 - 2^32).
  { unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. rewrite Z.shiftl_mul_pow2 by lia.
    change (2 ^ Z.of_N 32) with (2^32). Z.div_mod_to_equations. nia. }
  set (W := bv_swrap 32 (Z.shiftl u3 24)) in *.
  assert (EW : exists h, (h = 0 \/ h = 2^32 - 1) /\ W mod 2^64 = u3 * 2^24 + h * 2^32).
  { destruct SW as [E|E]; rewrite E; [exists 0| exists (2^32 - 1)]; (split; [lia|]); Z.div_mod_to_equations; nia. }
  destruct EW as (h & Hh & EWm). rewrite EWm.
  replace (u3 * 2 ^ 24 + h * 2 ^ 32) with (Z.shiftl (Z.shiftl (u3 + h * 256) 8) 16) by (rewrite !Z.shiftl_mul_pow2 by lia; lia).
  rewrite <- Z.shiftl_lor. rewrite (Z.lor_comm u2), (lor_shiftl_add u2 (u3 + h * 256) 8) by lia.
  rewrite Z.lor_comm, (lor_shiftl_add (u0 + u1 * 2^8) (u2 + (u3 + h * 256) * 2^8) 16) by lia.
  Z.div_mod_to_equations. nia.
Qed.

Section C.
  Variables (sp0 : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw) (arg0 arg1 : list byte) (TID : Z)
            (J8 : list byte) (S4 S5 S6 S7 S8 S9 S10 S11 : word).
  Hypothesis VSP : dvalid_sp sp0 argv envp.
  Hypothesis VARGV : valid_argv argv.
  Hypothesis VENVP : valid_envp envp.
  Hypothesis EARGV : argv = [arg0; arg1].
  Hypothesis HT : 0 < TID < 4194304.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis FREE : rfree_stmt.
  Hypothesis FPR : @fprintf_diag_stmt_r2 PState.
  Hypothesis FWX : fwritex_stderr_stmt.
  Hypothesis SWF : stdio_write_flush_stmt.
  Hypothesis FWR : @fwrite_diag_stmt PState.
  Hypothesis TOW : towrite_stmt.
  Variable runD : Z -> list Z -> list Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PState (Z * Z).     (* [DSL] the VM's model (gs ProgD.runDP ..): (bitmap, config, payload) -> (status, allocation count) *)

  Notation usp0 := (bv_unsigned sp0).
  Notation gpv := (Z_to_bv 64 AddrU.l___global_pointer_).
  Notation tpv := (Z_to_bv 64 RATP).
  Notation IMGB := (pimg sp0 argv envp uid hw draw).
  Notation LO' := (LO sp0).
  Notation BASE' := (BASE sp0 argv envp uid hw draw TID).
  Notation FRAME' mm := (MFRAME sp0 argv mm J8 S7 S6 S5 S4).
  Notation RDONE' := (RDONE sp0 argv envp uid hw draw TID J8 S4 S5 S6 S7 S8 S9 S10 S11).
  Ltac hyps := first [exact VSP | exact VARGV | exact VENVP | exact EARGV | exact HT | exact MALLOC | exact FREE | exact FPR | exact FWX | exact SWF | exact FWR | exact TOW].

  (** general state: s8..s11 the caller's; x8 = s0 free here (2 until the header is decoded) *)
  Notation GST pc x1 t0 t1 t2 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm :=
    (MS (mkR x1 (Z_to_bv 64 (usp0 + -128)) gpv tpv t0 t1 t2 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 S8 S9 S10 S11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom psegs)).

  (** main's post as a constant *)
  Definition RQEXIT (code : Z) (s : PState) : machine_state -> Prop := pat_exit code s.

  (** the rest of [main_modelD] after read_all returned [RdDone buf content] ([DSL]: choice-free; DslSpec/DriverD.main_modelD's text,
      so [main_model_eq] is by computation; target_alloc_init is machine-only, the count comes back from [runD]) *)
  Definition main_tail (buf : bptr) (cw bitmap L : Z) (content : list Z) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PState Z :=
    '(status, n) <- runD bitmap (hdr_config L content) (hdr_payload L content) ;;
    raw_free buf ;;;
    mret (if Z.testbit cw 15 then count_status n else status).

  Definition main_rest (buf : bptr) (content : list Z) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PState Z :=
    let len := zlength content in
    if len <? HDR_MIN then io_diag Prog.io DShortHdr ;;; raw_free buf ;;; mret 2
    else
      let cfg_word := le16 content in
      let config_len := Z.land cfg_word 0x7fff in
      if len <? HDR_MIN + config_len then io_diag Prog.io DCfgOverrun ;;; raw_free buf ;;; mret 2
      else main_tail buf cfg_word (hdr_bitmap config_len content) config_len content.

  Lemma main_model_eq : main_modelD Prog.io raw_malloc raw_free PREAD_STAGE runD (argv_Z argv)
    = (ra <- read_all Prog.io raw_malloc raw_free PREAD_STAGE (map bv_unsigned arg1) ;;
       match ra with RdExit => mret 2 | RdDone buf content => main_rest buf content end).
  Proof. unfold main_modelD, argv_Z. rewrite EARGV. reflexivity. Qed.

  (** [BASE'] after target_alloc_init(bitmap): the statics are [trun_cells1 _ bitmap] instead of [trun_cells0] ([DSL]) *)
  Definition BASE1 (mm : mem) (bitmap : Z) : Prop :=
    stk psegs mm LO' (usp0 + -128) /\ mem_inv psegs mm /\ RSTAT TID mm /\ rauxv_ok mm usp0 /\ bytes_at psegs mm usp0 IMGB
    /\ stderr_file0 mm /\ stdout_file mm stdout_init /\ trun_cells1 mm bitmap.

  (** pure header facts *)
  Definition HDR (A cap : Z) (DATA : list byte) (cw L cfg sc : Z) : Prop :=
    6 + L <= Z.of_nat (length DATA) /\ Z.of_nat (length DATA) <= cap /\ cap <= MAX_INPUT /\ rblock_range A cap
    /\ 0 <= cw < 65536 /\ L = Z.land cw 32767 /\ 0 <= L < 32768 /\ L <= cw /\ cw = le16 (map bv_unsigned DATA)
    /\ cfg = (if 0 <? L then znth (map bv_unsigned DATA) 2 else 0) /\ 0 <= cfg < 256
    /\ -128 <= sc < 128 /\ (Z.testbit cw 15 = (sc <? 0)).

  (** the state at        : header decoded, [alloc_init] done; s0 = A+2 (config), s1 = A (buffer), s2 = L,
      s3 = A+6+L (payload), s4 = len-6-L, s5 = the sign-extended byte 1 (count flag = its sign), s6 = &read_stage *)
  Definition RUN0 (bufp : bptr) (A cap : Z) (DATA : list byte) (cw L cfg sc BM : Z) (s : PState) (ms : machine_state) : Prop :=      (* [DSL] + BM = the bitmap armed *)
    exists (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x23 : word) (F : bvmap 5 word) (fc : bv 32) (mm : mem)
           (junk : list byte) (errv : word),
      ms = GST (addr! (AddrU.f_main + 0x160)) x1 t0 t1 t2 (Z_to_bv 64 (A + 2)) (Z_to_bv 64 A) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 L) (Z_to_bv 64 (A + 6 + L)) (Z_to_bv 64 (Z.of_nat (length DATA) - 6 - L)) (Z_to_bv 64 sc) (Z_to_bv 64 PREAD_STAGE) x23 t3 t4 t5 t6 F fc mm
      /\ HDR A cap DATA cw L cfg sc /\ BM = hdr_bitmap L (map bv_unsigned DATA)
      /\ RHEAP s [(bufp, A, cap)] mm /\ ps_so s = stdout_init
      /\ rw_cells psegs mm A [CB (length DATA) DATA; CB (Z.to_nat (cap - Z.of_nat (length DATA))) junk]
      /\ FRAME' mm /\ BASE1 mm BM /\ rw_cells psegs mm RERRNO [C4 errv] /\ frm0 fc.

  (** *** "diagnostic (fwrite, 31 bytes); free(buf); return 2": from the shared [jal fwrite] at        
      with a0 = the string, a1 = 31, a2 = 1, a3 = stderr, s0 = 2, s1 = the buffer *)
  Lemma diagC_exit : forall (d : diag_msg) (msg : list Z) (PA : Z) (s : PState) (bufp : bptr) (A cap : Z)
      x1 t0 t1 t2 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (mm : mem) (errv : word),
    s_diag (St:=PState) d = stderr_fwrite msg -> ro_bytes_b psegs PA (zbytes msg) = true -> zlength msg = 31 -> Forall (fun c => 0 <= c < 256) msg ->
    AddrU.img_lo <= PA -> PA + 31 <= AddrU.seg2_lo ->
    RHEAP s [(bufp, A, cap)] mm -> ps_so s = stdout_init -> FRAME' mm -> BASE' mm -> rw_cells psegs mm RERRNO [C4 errv] ->
    implM psegs (s_diag d ;;; raw_free bufp ;;; mret 2) s RQEXIT
      (GST (addr! (AddrU.f_main + 0x1f0)) x1 t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 A) (Z_to_bv 64 PA) (Z_to_bv 64 31) (Z_to_bv 64 1) (Z_to_bv 64 AddrU.d___stderr_FILE) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm).
  Proof.
    intros until errv. intros ED RO ML RNG LOA HIA P0 SO FR BA ERR.
    pose proof (sp_facts sp0 argv envp VSP) as SF. unfold LO in SF.
    pose proof BA as (ST & MI & RS & AUX & IMG & SE & SOF & TR). unfold LO in ST. unfold RERRNO in ERR. unfold MFRAME in FR.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (bufp, A, cap) P0 ltac:(left; reflexivity)) as BR. cbn [blk_addr blk_size fst snd] in BR.
    pose proof BR as (BR1 & BR2 & BR3 & BR4 & BR5). atop_facts.
    rewrite ED.
    unfold implM. iprefix. zstep. apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s RQEXIT msx) end.
    eapply implM_bind.
    { eapply (FWR) with (lo := usp0 - STK_SPAN) (canary := CAN) (s := msg);
        [exact TOW| apply stderr_file0_wfile0; exact SE| rewrite unsigned_lit by lia; apply rodata_bytes; [exact MI| exact RO| lia| lia]
        | exact RNG | rewrite ML; lia| rewrite ML; reflexivity| reflexivity| reflexivity
        | rewrite unsigned_lit by lia; exact ST
        | rewrite unsigned_lit by lia; unfold FWRITE_DEPTH; lia| unfold GLOBALS_TOP; lia
        | rewrite !unsigned_lit by lia; lia
        | rewrite !unsigned_lit by lia; lia
        | rewrite !unsigned_lit by lia; lia
        | rewrite !unsigned_lit by lia; lia
        | apply (RHEAP_ssp _ _ _ P0)| exact MI]. }
    cbv beta. intros [] st' ms' PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 & -> & MUc & WMc & MI1 & ST1 & SEW & SSP1 & ->).
    ua. rewrite !unsigned_lit in MUc by lia. rewrite !unsigned_lit in ST1 by lia.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_main + 0x1f4)))) with (Z_to_bv 64 (addr! (AddrU.f_main + 0x1f4))) by (symmetry; rpc).
    pose proof (magree_of_munch psegs _ _ _ MUc WMc) as AG.
    assert (OUT : forall a, (usp0 - 128 <= a /\ ~ (AddrU.d___stderr_FILE <= a < AddrU.d___stderr_FILE + 232)) -> (fun a0 : Z => outside [(usp0 - STK_SPAN, usp0 + -128); (AddrU.d___stderr_FILE, AddrU.d___stderr_FILE + 232)] a0) a).
    { intros a Ha. cbn. lia. }
    assert (OUT2 : forall a, (AddrU.img_lo <= a < AddrU.img_hi /\ ~ (AddrU.d___stderr_FILE <= a < AddrU.d___stderr_FILE + 232)) -> (fun a0 : Z => outside [(usp0 - STK_SPAN, usp0 + -128); (AddrU.d___stderr_FILE, AddrU.d___stderr_FILE + 232)] a0) a).
    { intros a Ha. cbn. lia. }
    apply (rw_cells_magree psegs _ _ _ _ _ AG) in FR; [| intros a Ha; apply OUT; cbn in Ha; lia].
    apply (rw_cells_magree psegs _ _ _ _ _ AG) in ERR; [| intros a Ha; apply OUT2; cbn in Ha; lia].
    assert (RS1 : RSTAT TID m1) by (eapply (RSTAT_agree TID _ _ _ AG); [intros a Ha; apply OUT2; unfold rstat_addr in Ha; lia| exact RS]).
    assert (SOF1 : stdout_file m1 stdout_init) by (eapply (stdout_file_agree _ _ _ _ AG); [intros a Ha; apply OUT2; unfold stdout_addr in Ha; lia| exact SOF]).
    assert (AUX1 : rauxv_ok m1 usp0).
    { eapply rauxv_ok_frame; [exact AUX| exact MUc| exact WMc|]. unfold RAUXV_CELL, RLIBC in *.
      constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia| constructor]. }
    assert (P1 : RHEAP s [(bufp, A, cap)] m1).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact P0| exact MUc| exact WMc|].
      constructor; [left; cbn [fst snd]; atop_facts; lia|]. constructor; [| constructor].
      right; left. cbn [fst snd]. unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. lia. }
    clear MUc WMc AG OUT OUT2.
    (* free(buf) *)
    unfold implM. iprefix. zstep. zstep. apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s RQEXIT msx) end.
    eapply implM_bind.
    { unfold rfree_stmt in FREE.
      eapply FREE with (lo := usp0 - STK_SPAN) (B := usp0) (p := bufp) (A := A) (n := cap); try reflexivity; unfold RATP;
        rewrite ?(unsigned_lit (addr! (AddrU.d_builtin_tls + 0xc8))) by lia; rewrite ?(unsigned_lit (usp0 + -128)) by lia;
        first [ exact P1 | left; reflexivity | exact AUX1 | exact ST1 | exact MI1 | exact ERR | unfold RFREE_STACK; lia | lia ]. }
    cbv beta. intros [] s2 ms2 PO.
    destruct PO as (w0 & w1 & w2 & rb0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 & -> & MI3 & ST3 & ERR3 & AUX3 & HPR3 & FAE3 & SOE3 & HEAP3).
    rewrite ?(unsigned_lit (usp0 + -128)) in ST3 by lia. rewrite ?(unsigned_lit (usp0 + -128)) in HPR3 by lia.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_main + 0x1fc)))) with (Z_to_bv 64 (addr! (AddrU.f_main + 0x1fc))) by (symmetry; rpc).
    cbn [lb_remove filter bptr_eqb fst snd] in HEAP3, HPR3.
    apply implM_ret. change (RQEXIT 2 s2) with (pat_exit 2 s2).
    eapply (main_return sp0 argv envp TID VSP HT 2 s2).
    - unfold MFRAME. eapply rheap_pres_rw_cells; [exact HPR3| exact FR| left; cbn; lia].
    - unfold LO. first [exact ST3| replace (usp0 - STK_SPAN) with (usp0 + STK_SPAN_NEG) by lia; exact ST3].
    - eapply RSTAT_heap_pres; [exact HPR3| exact RS1].
    - rewrite bptr_eqb_refl in HEAP3 || idtac. exact HEAP3.
    - rewrite SOE3, SO. eapply stdout_file_heap_pres; [exact HPR3| exact SOF1].
    - apply stderr_wfile0_file. eapply (stderr_wfile0_heap_pres); [exact HPR3| exact SEW].
    - exact MI3.
  Qed.
  (** *** from [RDONE] (       ) to [RUN0] (       ), or out through a diagnostic *)
  Lemma phaseC : forall bufp content s ms,
    RDONE' bufp content s ms ->
    (forall DATA A cap cw L cfg sc BM s1 ms1, content = map bv_unsigned DATA -> RUN0 bufp A cap DATA cw L cfg sc BM s1 ms1 ->
       implM psegs (main_tail bufp cw BM L content) s1 RQEXIT ms1) ->
    implM psegs (main_rest bufp content) s RQEXIT ms.
  Proof.
    intros bufp content s ms RD K.
    destruct RD as (x1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & x23 & F & fc & mm & A & cap & P1v & fd & DATA & junk & errv
                    & -> & HC & BU & FR & BA & ERR & FRM).
    pose proof (sp_facts sp0 argv envp VSP) as SF. unfold LO in SF.
    pose proof BA as (ST & MI & RS & AUX & IMG & SE & SOF & TR). unfold LO in ST. pose proof ERR as ERR0. unfold RERRNO in ERR. pose proof FR as FR0. unfold MFRAME in FR.
    pose proof BU as (P0 & FA0 & SO0 & HA & BLK & [CAPR CAPK] & LENR & BR). unfold MAX_INPUT in CAPR.
    pose proof BR as (BR1 & BR2 & BR3 & BR4 & BR5). atop_facts.
    assert (LENZ : zlength content = Z.of_nat (length DATA)) by (rewrite HC; unfold zlength; rewrite length_map; reflexivity).
    pose proof BLK as BLKB. apply (proj1 (rw_cells_app _ _ _ [CB (length DATA) DATA] _)) in BLKB. destruct BLKB as [BLKB _].
    apply rw_cells_bytes_at in BLKB. cbn [cells_bytes cbytes app] in BLKB. rewrite app_nil_r in BLKB.
    unfold main_rest. rewrite LENZ. unfold HDR_MIN.
    remember (length DATA) as nD eqn:HnD.
    pose proof RS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G28 & GD0).
    unfold implM at 1. iprefix. zstep. zstep. if_cases K0; zify_cond K0.
    { (* len < 6: "input shorter than header" *)
      replace (Z.of_nat nD <? 6) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s RQEXIT msx) end.
      cbn [io_diag io_S].
      eapply (diagC_exit DShortHdr s_short S_SHORT); [reflexivity| apply s_short_ro| reflexivity| unfold s_short; apply Forall_app; split; [apply str_range| constructor; [lia| constructor]]
        | unfold S_SHORT; lia| unfold S_SHORT; lia| exact P0| exact SO0| exact FR0| exact BA| exact ERR0]. }
    (* len >= 6: the config word *)
    replace (Z.of_nat nD <? 6) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota.
    destruct (list6 DATA ltac:(lia)) as (d0 & d1 & d2 & d3 & d4 & d5 & rest & ED). subst DATA. subst content.
    pose proof (byte_range d0) as Rd0. pose proof (byte_range d1) as Rd1. pose proof (byte_range d2) as Rd2.
    rewrite le16_cons.
    remember (bv_unsigned d0 + bv_unsigned d1 * 256) as cw eqn:Ecw.
    assert (RL : 0 <= Z.land cw 32767 <= cw) by (rewrite land15_mod; Z.div_mod_to_equations; lia).
    pose proof (u8ro_read psegs mm _ _ 1 d1 (wa (A + 1)) BLKB eq_refl ltac:(lia) eq_refl) as R1.
    zstep. clear R1. cbv beta.
    pose proof (u8ro_read psegs mm _ _ 0 d0 (wa (A + 0)) BLKB eq_refl ltac:(lia) eq_refl) as R0.
    zstep. clear R0. cbv beta.
    (* slli 57; srli 49; or *)
    zstep. zstep. zstep.
    replace (bv_unsigned (sxb d1)) with ((sx8 (bv_unsigned d1)) mod 2^64) by (unfold sxb; rewrite Z_to_bv_unsigned, signed_byte; reflexivity).
    rewrite (cfg15_Z _ _ Rd0 Rd1). rewrite <- Ecw.
    remember (Z.land cw 32767) as L eqn:EL.
    zstep. zstep. if_cases K1; zify_cond K1.
    { (* len < config_len + 6: "config_len overruns input" *)
      replace (Z.of_nat nD <? 6 + L) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s RQEXIT msx) end.
      cbn [io_diag io_S].
      eapply (diagC_exit DCfgOverrun s_over S_OVER); [reflexivity| apply s_over_ro| reflexivity| unfold s_over; apply Forall_app; split; [apply str_range| constructor; [lia| constructor]]
        | unfold S_OVER; lia| unfold S_OVER; lia| exact P0| exact SO0| exact FR0| exact BA| exact ERR0]. }
    replace (Z.of_nat nD <? 6 + L) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota.
    zstep. zstep.
    (* the four bitmap bytes q[0..3] at A + 2 + L *)
    destruct (skipn4 (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest) (Z.to_nat (2 + L)) ltac:(cbn [length] in *; lia)) as (q0 & q1 & q2 & q3 & rest' & EQ4).
    pose proof (byte_range q0) as Rq0. pose proof (byte_range q1) as Rq1. pose proof (byte_range q2) as Rq2. pose proof (byte_range q3) as Rq3.
    assert (QB : bytes_at psegs mm (A + 2 + L) (q0 :: q1 :: q2 :: q3 :: rest')).
    { rewrite <- EQ4. rewrite <- (firstn_skipn (Z.to_nat (2 + L)) (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest)) in BLKB.
      apply bytes_at_app in BLKB. destruct BLKB as [_ X]. rewrite length_firstn in X.
      replace (A + Z.of_nat (Nat.min (Z.to_nat (2 + L)) (length (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest)))) with (A + 2 + L) in X by (cbn [length] in *; lia). exact X. }
    unfold hdr_bitmap. rewrite skipn_map, EQ4, le32_cons.
    remember (bv_unsigned q0 + bv_unsigned q1 * 256 + bv_unsigned q2 * 65536 + bv_unsigned q3 * 16777216) as BM eqn:EBM.
    assert (SH1 : 0 <= Z.shiftl (bv_unsigned q1) 8 < 2^64) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
    assert (SH2 : 0 <= Z.shiftl (bv_unsigned q2) 16 < 2^64) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
    assert (SH3 : 0 <= Z.shiftl (bv_unsigned q3) 24 < 2^64) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
    pose proof (u8ro_read psegs mm _ _ 1 q1 (wa (A + 2 + L + 1)) QB eq_refl ltac:(lia) eq_refl) as R1.
    zstep. clear R1. cbv beta.
    pose proof (u8ro_read psegs mm _ _ 0 q0 (wa (A + 2 + L)) QB eq_refl ltac:(lia) ltac:(unfold wa; f_equal; lia)) as R0.
    zstep. clear R0. cbv beta.
    pose proof (u8ro_read psegs mm _ _ 2 q2 (wa (A + 2 + L + 2)) QB eq_refl ltac:(lia) eq_refl) as R2.
    zstep. clear R2. cbv beta.
    pose proof (u8ro_read psegs mm _ _ 3 q3 (wa (A + 2 + L + 3)) QB eq_refl ltac:(lia) eq_refl) as R3.
    zstep. clear R3. cbv beta.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* [DSL] jal target_alloc_init =              (bitmap) + dsl_alloc_armed := 1: RDriver_iface.ptarget_alloc_init_spec over the image-state statics of [BASE'] *)
    all: match goal with |- ?g => idtac "ATCALL" g end.
    pose proof TR as ((AEI & AEL & AEX) & DSI & SOP & HC).
    zstep.
    eapply evt_cut.
    { eapply (ptarget_alloc_init_spec BM) with (lo := LO'); try unfold LO;
        [rewrite unsigned_lit by lia; exact ST | rewrite unsigned_lit by lia; lia | unfold GLOBALS_TOP; lia | exact (conj AEI (conj AEL AEX)) | exact DSI | exact MI
        | rewrite Z_to_bv_unsigned; subst BM; apply bm_low32; lia ]. }
    cbv beta. intros ms1 PO1.
    destruct PO1 as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & MU1 & WM1 & MI1 & ST1 & AE1 & DS1).
    rewrite unsigned_lit in MU1, ST1 by lia.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_main + 0x160)))) with (Z_to_bv 64 (addr! (AddrU.f_main + 0x160))) by (symmetry; rpc).
    pose proof (magree_of_munch psegs _ _ _ MU1 WM1) as AG1.
    assert (EPB : PAEF_BLOCK = ltac:(let v := eval cbv in PAEF_BLOCK in exact v)) by reflexivity.
    assert (EPD : PDSL_STATICS = ltac:(let v := eval cbv in PDSL_STATICS in exact v)) by reflexivity.
    assert (OUT1 : forall a, ((a < usp0 + -128 - 16 \/ usp0 + -128 <= a) /\ ~ (PAEF_BLOCK <= a < PAEF_BLOCK + 12) /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 1)) ->
                   (fun a0 : Z => outside [(usp0 + -128 - 16, usp0 + -128); (PAEF_BLOCK, PAEF_BLOCK + 12); (PDSL_STATICS, PDSL_STATICS + 1)]%Z a0) a).
    { intros a Ha. cbn. lia. }
    rewrite EPB, EPD in OUT1.
    apply (rw_cells_magree psegs _ _ _ _ _ AG1) in FR; [| intros a Ha; apply OUT1; cbn in Ha; lia].
    apply (rw_cells_magree psegs _ _ _ _ _ AG1) in ERR; [| intros a Ha; apply OUT1; cbn in Ha; unfold RERRNO in Ha; lia].
    apply (rw_cells_magree psegs _ _ _ _ _ AG1) in ERR0; [| intros a Ha; apply OUT1; cbn in Ha; unfold RERRNO in Ha; lia].
    apply (rw_cells_magree psegs _ _ _ _ _ AG1) in BLK; [| intros a Ha; apply OUT1; cbn in Ha; atop_facts; lia].
    assert (P1 : RHEAP s [(bufp, A, cap)] m1).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact P0| exact MU1| exact WM1|].
      constructor; [left; cbn [fst snd]; atop_facts; lia|].
      constructor; [right; left; cbn [fst snd]; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; lia|].
      constructor; [right; left; cbn [fst snd]; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; lia| constructor]. }
    assert (BA1 : BASE1 m1 BM).
    { split; [exact ST1|]. split; [exact MI1|].
      split; [eapply (RSTAT_agree TID _ _ _ AG1); [intros a Ha; apply OUT1; unfold rstat_addr in Ha; lia| exact RS]|].
      split. { eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1|]. unfold RAUXV_CELL, RLIBC in *.
               constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia| constructor]. }
      split; [eapply bytes_at_magree; [exact AG1| exact IMG| intros a Ha; apply OUT1; pose proof (IMGB_len sp0 argv envp uid hw draw VSP VARGV VENVP); lia]|].
      split; [eapply (stderr_file0_agree _ _ _ AG1); [intros a Ha; apply OUT1; unfold stderr_addr in Ha; lia| exact SE]|].
      split; [eapply (stdout_file_agree _ _ _ _ AG1); [intros a Ha; apply OUT1; unfold stdout_addr in Ha; lia| exact SOF]|].
      split; [exact AE1|]. split; [exact DS1|].
      split. { destruct SOP as [SP1 SP2]. split; (eapply (rw_cells_magree psegs _ _ _ _ _ AG1); [eassumption| intros a Ha; apply OUT1; cbn in Ha; unfold PGOT_STDOUT, PSTDOUT_CONST in Ha; lia]). }
      eapply (harness_cells_agree _ _ _ AG1); [| exact HC]. intros a Ha. apply OUT1. unfold PRELRO_LO, PRELRO_HI in Ha. lia. }
    clear AG1 OUT1 MU1 WM1.
    apply evt_done.
    replace (Z_to_bv 64 (A + 2 + L + 4)) with (Z_to_bv 64 (A + 6 + L)) by (f_equal; lia).
    replace (Z_to_bv 64 (Z.of_nat nD + - L + -6)) with (Z_to_bv 64 (Z.of_nat (length (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest)) - 6 - L)) by (f_equal; lia).
    replace (sxb d1) with (Z_to_bv 64 (sx8 (bv_unsigned d1))) by (unfold sxb; rewrite signed_byte; reflexivity).
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s RQEXIT msx) end.
    eapply (K (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest) A cap cw L _ (sx8 (bv_unsigned d1)) BM); [reflexivity|].
    unfold RUN0. do 22 eexists. split; [reflexivity|].
    split.
    { unfold HDR. cbn [length] in *. rewrite le16_cons, znth2_cons. unfold MAX_INPUT.
      split; [lia|]. split; [lia|]. split; [lia|]. split; [exact BR|]. split; [lia|]. split; [exact EL|].
      split; [rewrite EL, land15_mod; Z.div_mod_to_equations; lia|]. split; [lia|]. split; [exact Ecw|]. split; [reflexivity|].
      split; [destruct (0 <? L); lia|].
      split; [unfold sx8; destruct (Z.ltb_spec (bv_unsigned d1) 128); lia|].
      rewrite Ecw, (testbit15 _ _ Rd0 Rd1). unfold sx8.
      destruct (Z.ltb_spec (bv_unsigned d1) 128); [rewrite (proj2 (Z.leb_gt _ _)) by lia; symmetry; apply Z.ltb_ge; lia | rewrite (proj2 (Z.leb_le _ _)) by lia; symmetry; apply Z.ltb_lt; lia]. }
    split; [unfold hdr_bitmap; rewrite skipn_map, EQ4, le32_cons; exact EBM|].
    split; [exact P1|]. split; [exact SO0|].
    split; [rewrite HnD in BLK; exact BLK|]. split; [unfold MFRAME; exact FR|]. split; [exact BA1|]. split; [exact ERR| exact FRM].
  Qed.
End C.
End CANSEC1.
