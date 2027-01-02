(** * MgH.MgBridges3 — minigzip S2 (       ): the fprintf(stderr, ...) callee shapes (MgCallees2's
    [mgc_cant_gzopen]), discharged from        's [MgU.MgS.FprintfE.fprintf_genE_proof] (the raw fprintf at 0x282c0 over
    the [outsk OUT_stderr] model on a (buffer, state) pair, its post [stderr_wfileE]) at FWE / FLS from
    [P.F_fwritex_stderr] / [P.F_stdio_flush] over [MgU.P.F_stdio_write.stdio_write_proof]; the model side through
    [MgU.P.Printf_bridge.stderr_bridge] (P/F_fprintf's pattern); the env and the frame through [MgU.MgH.MgBridges2.bridge_munch]
    at W = the free stack and stderr's FILE. *)

From Stdlib Require Import String.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep Mem Cells ZBridge Ceiling Frame ITree ITreeLeaf
  MonadX Nodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prelim Stdio Prog PrintfModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Stdio_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Printf_stdio_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Printf_pieces.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Printf_bridge.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_stdio_write.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_fwritex_stderr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_stdio_flush.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require F_vsnprintf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require F_vfprintf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Printf_lib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FwriteE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FprintfE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocTree.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Z_drep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import PFetchGM.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzBridgesF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzBridgesOW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzOpenMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzBridgesRW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzGhost.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgEnvKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees3.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgFrame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgKeep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgGzu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgBridges.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgBridges2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** The format at FMT_CANT, with its NUL. *)
Definition FMT_CANT_S : list Z := str "%s: can't gzopen %s" ++ [10; 0].

(** musl's pieces of that format at (NULL, name): [pieces_cant_gzopen] without its leading empty piece (an empty
    piece is no output: [stderr_fprintf] of the two lists is the same function). *)
Definition pieces_cant8 (name : list Z) : list (list Z) :=
  [ []; []; NULLSTR; str ": can't gzopen "; []; []; name; [10] ].

Lemma conv_pieces_sn0 :
  conv_pieces 0 {| d_fl := 0; d_w := 0; d_p := -1; d_xp := false; d_t := 115; d_ty := T_PTR |} PA_sn
  = Some ([[]; NULLSTR], 6).
Proof. vm_compute. reflexivity. Qed.

Lemma printf_pieces_cant : forall s, zlength s < PrintfModel.INT_MAX - 256 ->
  printf_pieces FMT_CANT_S [PA_sn; PA_s s] = Some (pieces_cant8 s, 22 + zlength s).
Proof.
  intros s Hs. pose proof (zlength_nonneg' s) as H0. unfold printf_pieces_f.
  change (Datatypes.length FMT_CANT_S) with 21%nat.
  ppl_step. rewrite conv_pieces_sn0. cbv beta iota. ppl_step. ppl_step. rewrite conv_pieces_s by lia. cbv beta iota.
  rewrite (ppl_noargs_shift 18 [10; 0] (21 + zlength s) [[10]] 1 ltac:(vm_compute; reflexivity)) by lia.
  unfold pieces_cant8. cbv -[zlength Z.add]. do 2 f_equal; try lia.
Qed.

Lemma fmt_cant_range : Forall (fun c => 0 <= c < 256) FMT_CANT_S.
Proof.
  apply Forall_forall. intros x Hx. vm_compute in Hx.
  repeat (destruct Hx as [<-|Hx]; [lia|]). destruct Hx.
Qed.

Lemma stderr_fprintf_cant8 : forall {St : Type} name,
  @stderr_fprintf St (pieces_cant_gzopen name) = @stderr_fprintf St (pieces_cant8 name).
Proof. intros St name. reflexivity. Qed.

(** P/F_fprintf's model bridge, generic: the raw fprintf's [outsk] walk on ([], st) refines [stderr_fprintf] at st
    (the outsk leaves keep the state). *)
Lemma stderr_fprintf_outsk : forall {St : Type} (ps : list (list Z)) (st : St) (P : St -> machine_state -> Prop)
    (Q : unit -> St -> machine_state -> Prop) (ms : machine_state),
  Forall (fun p => zlength p <= OUT_MAX) ps ->
  implM usegs (outsk OUT_stderr ps (FLUSH_stderr (St:=St))) ([], st) (fun _ bs ms' => P (snd bs) ms') ms ->
  (forall ms', P st ms' -> Q tt st ms') ->
  implM usegs (stderr_fprintf ps) st Q ms.
Proof.
  intros St ps st P Q ms SZ H HPQ. unfold stderr_fprintf, implM in *.
  eapply impl_epost_mono.
  - eapply (stderr_bridge usegs ps [] st (fun s' ms' => Q tt s' ms') _ SZ).
    eapply impl_mono; [eapply (impl_tforall usegs (at_node usegs) _ _ _ _ (outsk_flush_leaves ps [] st)); exact H|].
    intros [|[[] [b s']]] ms' [H1 H2]; cbn in H1, H2 |- *; [exact I|]. subst s'. apply HPQ. exact H1.
  - intros [[] s'] ms' H'. exact H'.
Qed.

(** The format at FMT_ERROR, "%s: %s\n", with its NUL; its pieces at (NULL, s); [pieces_error] without its leading
    empty piece. *)
Definition FMT_ERROR_S : list Z := str "%s: %s" ++ [10; 0].
Definition pieces_err8 (s : list Z) : list (list Z) := [ []; []; NULLSTR; str ": "; []; []; s; [10] ].

Lemma printf_pieces_err_s : forall s, zlength s < PrintfModel.INT_MAX - 256 ->
  printf_pieces FMT_ERROR_S [PA_sn; PA_s s] = Some (pieces_err8 s, 9 + zlength s).
Proof.
  intros s Hs. pose proof (zlength_nonneg' s) as H0. unfold printf_pieces_f.
  change (Datatypes.length FMT_ERROR_S) with 8%nat.
  ppl_step. rewrite conv_pieces_sn0. cbv beta iota. ppl_step. ppl_step. rewrite conv_pieces_s by lia. cbv beta iota.
  rewrite (ppl_noargs_shift 5 [10; 0] (8 + zlength s) [[10]] 1 ltac:(vm_compute; reflexivity)) by lia.
  unfold pieces_err8. cbv -[zlength Z.add]. do 2 f_equal; try lia.
Qed.

Lemma printf_pieces_err_n : printf_pieces FMT_ERROR_S [PA_sn; PA_sn] = Some (pieces_err8 NULLSTR, 15).
Proof. vm_compute. reflexivity. Qed.

Lemma fmt_error_range : Forall (fun c => 0 <= c < 256) FMT_ERROR_S.
Proof.
  apply Forall_forall. intros x Hx. vm_compute in Hx.
  repeat (destruct Hx as [<-|Hx]; [lia|]). destruct Hx.
Qed.

Section Br3.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** fprintf(stderr, "%s: can't gzopen %s\n", NULL, D). *)
Theorem mgc_cant_gzopen_ok : mgc_cant_gzopen FPRINTF_DEPTH.
Proof.
  intros name D st0 Hnl. unfold call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
    Henv (Es & Hsf & -> & -> & -> & Hnz & Hplace & ->) Hlo Hsp Hfc. subst st0.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT.
  pose proof Henv as Henv0. apply genvW_genv in Henv0. destruct Henv0 as [E Hloc].
  pose proof E as (HR & Hrel & Hax & HspB & HB62 & Hst0 & HloS & Hac & Hgt & (errv & Herrno) & Htp & Hmi0 & Hgfd
                   & H47).
  unfold FPRINTF_DEPTH in Hlo. unfold zlen in Hnl.
  (* the name as printf's %s argument *)
  assert (Harg : arg_ok RSTDERR (bv_unsigned sp - 80 - 352) 80 m lo (bv_unsigned sp)
                   (bv_unsigned sp - 80 - MgU.P.F_vfprintf.VF_FRAME) (wz D) (PA_s name)).
  { cbn [arg_ok]. unfold MgU.P.F_vfprintf.VF_FRAME.
    destruct Hplace as [(HspD & sl & Hb & Hsl) | (Hro & Hslk)].
    - pose proof (bytes_at_bound _ _ _ _ Hb) as HbB.
      unfold to_bytes in HbB. rewrite length_app, length_map, length_app in HbB. cbn [length] in HbB.
      rewrite unsigned_lit by lia.
      exists sl. unfold zlength.
      split.
      { replace (MgU.P.Printf_lib.zb name ++ Z_to_bv 8 0 :: sl) with (to_bytes (name ++ [0]) ++ sl)
          by (unfold to_bytes, MgU.P.Printf_lib.zb; rewrite map_app, <- app_assoc; reflexivity).
        exact Hb. }
      split; [exact Hnz|].
      split; [pose proof (Z.mod_pos_bound (- (D + Z.of_nat (length name) + 1)) 8 ltac:(lia)); lia|].
      split; [lia|]. split; [right; lia|]. split; [right; lia|]. split; [right; lia| right; lia].
    - destruct (ro_path_at m D name Hmi Hro Hslk) as (sl & HPb & Hpad & HP1 & HPt & Hnn).
      assert (Lb : length (bytes_of name) = length name) by (unfold bytes_of; apply length_map).
      rewrite Lb in Hpad, HPt.
      rewrite unsigned_lit by lia.
      exists sl. unfold zlength.
      split; [exact HPb|]. split; [exact Hnz|]. split; [exact Hpad|].
      split; [lia|]. split; [left; lia|]. split; [left; lia|]. split; [left; lia| left; lia]. }
  rewrite stderr_fprintf_cant8.
  pose proof (@fprintf_genE_proof GSt (fwritex_stderr_proof (fun St => @stdio_write_proof St))
                (stdio_write_flush_proof (fun St => @stdio_write_proof St))) as FG.
  unfold fprintf_genE_stmt in FG. cbv zeta in FG.
  eapply (stderr_fprintf_outsk (pieces_cant8 name) s
            (@vfprintf_stderrE_post GSt ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo rr_guard m)).
  - unfold pieces_cant8.
    repeat (apply Forall_cons; [ first [ unfold zlength, OUT_MAX; cbn; lia | vm_compute; discriminate ] | ]).
    apply Forall_nil.
  - eapply FG with (A := FMT_CANT) (fmt := FMT_CANT_S) (args := [PA_sn; PA_s name]) (lo := lo)
      (canary := rr_guard); clear FG.
    + reflexivity.
    + reflexivity.
    + exact Hsf.
    + apply MgU.P.F_vsnprintf.fmt_bytes_at; [exact Hmi | vm_compute; reflexivity | unfold FMT_CANT; lia
                                      | unfold FMT_CANT; vm_compute; discriminate].
    + exact fmt_cant_range.
    + vm_compute. reflexivity.
    + cbn [args_ok]. split; [cbn [arg_ok]; rewrite unsigned_lit by lia; reflexivity|].
      split; [exact Harg| exact I].
    + apply printf_pieces_cant. unfold zlength, PrintfModel.INT_MAX. lia.
    + vm_compute. reflexivity.
    + exact Hst.
    + unfold FPRINTF_DEPTH. lia.
    + unfold GLOBALS_TOP. lia.
    + lia.
    + exact (genvW_ssp _ _ _ _ _ _ _ Henv).
    + exact Hmi.
    + exact Hfc.
    + unfold FMT_CANT. lia.
    + unfold FMT_CANT, STATIC_SPLIT. vm_compute. discriminate.
  - intros ms' (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & Ft & fc' & m' & Ems & MU
                & WM & MI' & Hfc' & HF & ST' & Herr' & SSP').
    assert (WOK : Forall (rclient_write_ok (oblocks [] ++ cl_LB c))
                    [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)]).
    { apply Forall_cons; [left; cbn [fst]; lia|]. apply Forall_cons; [| constructor].
      right; left. cbn [fst snd]. unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. lia. }
    assert (OUT : forall a, (cl_B c <= a \/ RAUXV_CELL <= a < RAUXV_CELL + 8 \/ RELRO_LO <= a < RELRO_HI
                             \/ LOCALE_CELL <= a < LOCALE_CELL + 8) ->
                  outside [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] a).
    { intros a Ha. cbn [outside]. unfold RAUXV_CELL, RELRO_LO, RELRO_HI, LOCALE_CELL, RATP in *.
      repeat split; lia. }
    assert (KEPT : forall a, gkept c (bv_unsigned sp) a -> outside MG_STDERR_IV a ->
                   outside [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] a).
    { intros a Hk Ho. destruct (gkept_split c s m [] sp tp lo a Henv Hk) as [Ha|Ha];
        unfold MG_STDERR_IV in Ho; cbn [outside] in *; destruct Ho as [Ho _]; repeat split; lia. }
    assert (Herr2 : exists e : word, rw_cells usegs m' (errno_addr tp) [C4 e]).
    { exists errv. rewrite NTP in Herrno |- *. apply (rw_cells_transport usegs _ m m' _ _ Herrno MU WM).
      cbn [disjoint_from cells_size csize Nat.add]. rewrite unsigned_lit by (unfold RATP; lia).
      unfold RATP. split; [lia| split; [lia| exact I]]. }
    destruct (bridge_munch c s s m m' [] sp tp lo _ MG_STDERR_IV Henv MU WM MI' WOK OUT KEPT ST' Herr2 eq_refl
                (rd_keepW_refl s)) as [Henv' Hfr].
    unfold gz_post. exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, Ft, fc', m'.
    split; [exact Ems|]. split; [exact Hfc'|]. split; [exact Henv'|]. split; [exact Hfr|].
    split; [apply keeps_nil| exact Herr'].
Qed.

(** error(msg) = fprintf(stderr, "%s: %s\n", NULL, msg), at the strengthened shape: the raw fprintf runs at
    lo' = sp - FPRINTF_DEPTH (the message lies below that or above sp); the stack part [lo, lo') is untouched. *)
Theorem mgc_errorS_ok : mgc_errorS FPRINTF_DEPTH.
Proof.
  intros msg st0. unfold call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
    Henv (Es & Hsf & -> & -> & -> & Hmsg) Hlo Hsp Hfc. subst st0.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT.
  pose proof Henv as Henv0. apply genvW_genv in Henv0. destruct Henv0 as [E Hloc].
  pose proof E as (HR & Hrel & Hax & HspB & HB62 & Hst0 & HloS & Hac & Hgt & (errv & Herrno) & Htp & Hmi0 & Hgfd
                   & H47).
  unfold FPRINTF_DEPTH in Hlo, Hmsg.
  destruct (stk_split usegs m lo (bv_unsigned sp - 5632) (bv_unsigned sp) Hst ltac:(lia)) as [Hst1 Hst2].
  (* the message as printf's second argument *)
  assert (Hcase : exists (sp_ : list Z) (arg : parg) (r : Z),
            mg_error msg = stderr_fprintf (pieces_err8 sp_)
            /\ printf_pieces FMT_ERROR_S [PA_sn; arg] = Some (pieces_err8 sp_, r)
            /\ fp_calls (Datatypes.length FMT_ERROR_S) FMT_ERROR_S [PA_sn; arg] = []
            /\ Forall (fun p => zlength p <= OUT_MAX) (pieces_err8 sp_)
            /\ arg_ok RSTDERR (bv_unsigned sp - 80 - 352) 80 m (bv_unsigned sp - 5632) (bv_unsigned sp)
                 (bv_unsigned sp - 80 - MgU.P.F_vfprintf.VF_FRAME) a3 arg).
  { destruct msg as [bs|]; cbn [msg_atS] in Hmsg.
    - destruct Hmsg as (P & sl & -> & Hb & Hnz & Hlen & Hpad & HP0 & Hpl1 & Hpl2).
      unfold zlen in Hlen, Hpad, Hpl1, Hpl2.
      pose proof (bytes_at_bound _ _ _ _ Hb) as HbB.
      unfold to_bytes in HbB. rewrite length_app, length_map, length_app in HbB. cbn [length] in HbB.
      exists (cstr bs), (PA_s (cstr bs)), (9 + zlength (cstr bs)).
      split; [reflexivity|].
      split; [apply printf_pieces_err_s; unfold zlength, PrintfModel.INT_MAX; lia|].
      split; [vm_compute; reflexivity|].
      split.
      { unfold pieces_err8.
        repeat (apply Forall_cons; [ first [ unfold zlength, OUT_MAX; cbn; lia | vm_compute; discriminate ] | ]).
        apply Forall_nil. }
      cbn [arg_ok]. unfold MgU.P.F_vfprintf.VF_FRAME.
      rewrite unsigned_lit by lia.
      exists sl. unfold zlength.
      split.
      { replace (MgU.P.Printf_lib.zb (cstr bs) ++ Z_to_bv 8 0 :: sl) with (to_bytes (cstr bs ++ [0]) ++ sl)
          by (unfold to_bytes, MgU.P.Printf_lib.zb; rewrite map_app, <- app_assoc; reflexivity).
        exact Hb. }
      split; [exact Hnz|]. split; [exact Hpad|]. split; [lia|].
      split; [exact Hpl1|]. split; [exact Hpl2|].
      split; destruct Hpl1 as [Hq|Hq]; [left; lia| right; lia| left; lia| right; lia].
    - subst a3. exists NULLSTR, PA_sn, 15.
      split; [reflexivity|]. split; [exact printf_pieces_err_n|]. split; [vm_compute; reflexivity|].
      split.
      { unfold pieces_err8.
        repeat (apply Forall_cons; [ first [ unfold zlength, OUT_MAX; cbn; lia | vm_compute; discriminate ] | ]).
        apply Forall_nil. }
      cbn [arg_ok]. rewrite unsigned_lit by lia. reflexivity. }
  destruct Hcase as (sp_ & arg & r & Emg & Hpp & Hfp & Hsz & Harg).
  rewrite Emg.
  pose proof (@fprintf_genE_proof GSt (fwritex_stderr_proof (fun St => @stdio_write_proof St))
                (stdio_write_flush_proof (fun St => @stdio_write_proof St))) as FG.
  unfold fprintf_genE_stmt in FG. cbv zeta in FG.
  eapply (stderr_fprintf_outsk (pieces_err8 sp_) s
            (@vfprintf_stderrE_post GSt ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F (bv_unsigned sp - 5632) rr_guard m)).
  - exact Hsz.
  - eapply FG with (A := FMT_ERROR) (fmt := FMT_ERROR_S) (args := [PA_sn; arg]) (lo := (bv_unsigned sp - 5632))
      (canary := rr_guard); clear FG.
    + reflexivity.
    + reflexivity.
    + exact Hsf.
    + apply MgU.P.F_vsnprintf.fmt_bytes_at; [exact Hmi | vm_compute; reflexivity | unfold FMT_ERROR; lia
                                      | unfold FMT_ERROR; vm_compute; discriminate].
    + exact fmt_error_range.
    + vm_compute. reflexivity.
    + cbn [args_ok]. split; [cbn [arg_ok]; rewrite unsigned_lit by lia; reflexivity|].
      split; [exact Harg| exact I].
    + exact Hpp.
    + exact Hfp.
    + exact Hst2.
    + unfold FPRINTF_DEPTH. lia.
    + unfold GLOBALS_TOP. lia.
    + lia.
    + exact (genvW_ssp _ _ _ _ _ _ _ Henv).
    + exact Hmi.
    + exact Hfc.
    + unfold FMT_ERROR. lia.
    + unfold FMT_ERROR, STATIC_SPLIT. vm_compute. discriminate.
  - intros ms' (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & Ft & fc' & m' & Ems & MU
                & WM & MI' & Hfc' & HF & ST' & Herr' & SSP').
    assert (ST'' : stk usegs m' lo (bv_unsigned sp)).
    { apply (stk_merge usegs m' lo (bv_unsigned sp - 5632) (bv_unsigned sp)); [| exact ST' | lia].
      apply (stk_transport_disjoint usegs _ m m' lo (bv_unsigned sp - 5632) Hst1 MU WM).
      cbn [disjoint_from]. split; [lia| split; [lia| exact I]]. }
    assert (WOK : Forall (rclient_write_ok (oblocks [] ++ cl_LB c))
                    [((bv_unsigned sp - 5632), bv_unsigned sp); (RSTDERR, RSTDERR + 232)]).
    { apply Forall_cons; [left; cbn [fst]; lia|]. apply Forall_cons; [| constructor].
      right; left. cbn [fst snd]. unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. lia. }
    assert (OUT : forall a, (cl_B c <= a \/ RAUXV_CELL <= a < RAUXV_CELL + 8 \/ RELRO_LO <= a < RELRO_HI
                             \/ LOCALE_CELL <= a < LOCALE_CELL + 8) ->
                  outside [((bv_unsigned sp - 5632), bv_unsigned sp); (RSTDERR, RSTDERR + 232)] a).
    { intros a Ha. cbn [outside]. unfold RAUXV_CELL, RELRO_LO, RELRO_HI, LOCALE_CELL, RATP in *.
      repeat split; lia. }
    assert (KEPT : forall a, gkept c (bv_unsigned sp) a -> outside MG_STDERR_IV a ->
                   outside [((bv_unsigned sp - 5632), bv_unsigned sp); (RSTDERR, RSTDERR + 232)] a).
    { intros a Hk Ho. destruct (gkept_split c s m [] sp tp lo a Henv Hk) as [Ha|Ha];
        unfold MG_STDERR_IV in Ho; cbn [outside] in *; destruct Ho as [Ho _]; repeat split; lia. }
    assert (Herr2 : exists e : word, rw_cells usegs m' (errno_addr tp) [C4 e]).
    { exists errv. rewrite NTP in Herrno |- *. apply (rw_cells_transport usegs _ m m' _ _ Herrno MU WM).
      cbn [disjoint_from cells_size csize Nat.add]. rewrite unsigned_lit by (unfold RATP; lia).
      unfold RATP. split; [lia| split; [lia| exact I]]. }
    destruct (bridge_munch c s s m m' [] sp tp lo _ MG_STDERR_IV Henv MU WM MI' WOK OUT KEPT ST'' Herr2 eq_refl
                (rd_keepW_refl s)) as [Henv' Hfr].
    unfold gz_post. exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, Ft, fc', m'.
    split; [exact Ems|]. split; [exact Hfc'|]. split; [exact Henv'|]. split; [exact Hfr|].
    split; [apply keeps_nil|]. split; [exact Herr'| apply rd_keepW_refl].
Qed.

End Br3.
