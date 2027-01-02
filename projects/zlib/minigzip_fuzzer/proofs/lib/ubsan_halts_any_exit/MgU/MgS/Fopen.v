(** * MgS.Fopen —         (minigzip S2, 2026-11-03):    's __wrap_fopen (0x25074) against
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
    [GzStdioMg.mg_fopen].

    The wrapper seals the path ([MgU.GzH.MuslSealMg.seal_spec]: "     <name>" is <name>) and tail-calls musl's fopen
    (0x27c78): strchr("rwa", *mode), __fmodeflags (0x27d54: O_WRONLY|O_CREAT|O_TRUNC for "w" / "wb", 0 for
    "rb"), the openat inline (a7 = 56, AT_FDCWD, flags | O_LARGEFILE, 0666), __syscall_ret ([MgU.GzH.MuslSys.sysret_spec]),
    no fcntl (no 'e' in the mode), then __fdopen ([MgU.MgS.Fdopen.fdopen_proof]); when __fdopen gives NULL, the fd's
    close (a7 = 57, result ignored) and NULL.  The model's path is the sealed one: [bytes_of spath = seal pb]. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Bytes ITree Nodes Decode SysStep MonadX Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocTree.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RF_malloc_spec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Startup_glue.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_memset.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_stdio_write.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require Import MuslSealMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require Import MuslSys.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgS Require Import MKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FileCells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fdopen.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation usegs := ImageU.usegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation b8 := (Z_to_bv 8).

Definition FOPEN_STACK : Z := 32 + FDOPEN_STACK.

(** errno as C's [int] reads it (perror's lw). *)
Definition ev32 (v : word) : Z :=
  let u := bv_unsigned v mod 2 ^ 32 in if u <? 2 ^ 31 then u else u - 2 ^ 32.

Local Ltac nonul_tac := let H := fresh in intros H; cbn [In] in H; repeat destruct H as [H|H]; try contradiction;
  apply (f_equal (@bv_unsigned 8)) in H; vm_compute in H; discriminate.

Local Ltac lit8_fix :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m ?a (Z_to_le_bytes 8 ?z)) _) =>
      is_Zlit z;
      change (write_to_mem m a (Z_to_le_bytes 8 z)) with (write_to_mem m a (le8 (wz z))); mem_after_store
  | _ => idtac
  end.
Local Ltac zstep8 := zstep; lit8_fix.

(** A branch on literals, or on [bv_lts (wz v) (wz 0)] with [v] in range. *)
Local Ltac br_lit :=
  lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    first [ replace c with false
              by (symmetry; rewrite bv_lts_zero_r, unsigned_lit by lia; apply Z.leb_gt; lia)
          | replace c with true
              by (symmetry; rewrite bv_lts_zero_r, unsigned_lit by lia; apply Z.leb_le; lia)
          | replace c with true by (vm_compute; reflexivity)
          | replace c with false by (vm_compute; reflexivity) ];
    cbv_concl_iota
  end.

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Definition fopen_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (wr : bool) (LB : list block) (lo B : Z) (m : mem) (st : GSt)
    : (mfile + Z) -> GSt -> machine_state -> Prop :=
  fun r st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) (ev : word),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (match r with inl f => gaddr (mf_ptr f) | inr _ => 0 end))
              a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp)
    /\ rw_cells usegs m' (errno_addr tp) [C4 ev] /\ rauxv_ok m' B
    /\ ps_fa (gs_p st') = ps_fa (gs_p st) /\ ps_so (gs_p st') = ps_so (gs_p st)
    /\ match r with
       | inr e => ev32 ev = e /\ RHEAP (gs_p st') LB m' /\ ofl_cells m' 0
                  /\ rpres_but LB (bv_unsigned sp) [(OFL_HEAD, OFL_HEAD + 8)] m m'
       | inl f =>
           mf_wr f = wr /\ mf_buf f = [] /\ mf_eof f = false /\ 3 <= mf_fd f <= 4096
           /\ RHEAP (gs_p st') ((fst (mf_ptr f), gaddr (mf_ptr f), FILE_BLOCK) :: LB) m'
           /\ rblock_range (gaddr (mf_ptr f)) FILE_BLOCK /\ ofl_cells m' (gaddr (mf_ptr f))
           /\ rpres_but LB (bv_unsigned sp) [(OFL_HEAD, OFL_HEAD + 8)] m m'
           /\ exists (lk : Z) (junk : list byte), (lk = -1 \/ lk = 0)
              /\ rw_cells usegs m' (gaddr (mf_ptr f))
                   (ffile_cells (gaddr (mf_ptr f)) (wz (if wr then 4 else 8)) 0 0 0 0 0 (mf_fd f) (wz 0) lk (-1))
              /\ rw_cells usegs m' (gaddr (mf_ptr f) + 232) [CB 1032 junk]
       end.

Lemma ev32_small : forall e, 0 <= e < 2 ^ 31 -> ev32 (wz e) = e.
Proof.
  intros e He. unfold ev32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia.
  destruct (Z.ltb_spec e (2 ^ 31)); lia.
Qed.

(** Writes inside [Wa] only keep client memory outside [W] when [Wa] misses it. *)
Lemma rpres_but_of_munch : forall LB SP W Wa m1 m2,
  munch Wa m1 m2 -> wmono usegs m1 m2 ->
  (forall a, rclient_addr LB SP a -> outside W a -> outside Wa a) -> rpres_but LB SP W m1 m2.
Proof.
  intros LB SP W Wa m1 m2 MU WM HO a Ha Hc Hout. split.
  - apply MU. unfold wa. rewrite unsigned_lit by lia. apply HO; assumption.
  - intros Hv. apply WM. exact Hv.
Qed.

(** Writes inside [Wa], then a callee's [rpres_but] at a lower sp. *)
Lemma rpres_but_munch_then : forall LB SP SP' W Wa m1 m2 m3,
  munch Wa m1 m2 -> wmono usegs m1 m2 -> rpres_but LB SP' W m2 m3 -> SP' <= SP ->
  (forall a, rclient_addr LB SP a -> outside Wa a) -> rpres_but LB SP W m1 m3.
Proof.
  intros LB SP SP' W Wa m1 m2 m3 MU WM HP HS HO a Ha Hc Hout.
  assert (Hc' : rclient_addr LB SP' a) by (destruct Hc as [Hc|Hc]; [left; lia | right; exact Hc]).
  destruct (HP a Ha Hc' Hout) as [E Wv].
  assert (Hm : m2 (wa a) = m1 (wa a)) by (apply MU; unfold wa; rewrite unsigned_lit by lia; apply HO; exact Hc).
  split; [rewrite E; exact Hm|]. intros Hv. apply Wv. apply WM. exact Hv.
Qed.

(** fopen's own writes (its frames and errno) miss every client address. *)
Lemma fo_outside : forall s LB m lo SP E a, RHEAP s LB m -> alloc_ceiling <= lo -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo -> lo <= SP ->
  E = (symaddr (Symbols.Ubsan.s_builtin_tls + 0x24)%Z) -> rclient_addr LB SP a -> outside [(lo, SP); (E, E + 4)] a.
Proof.
  intros s LB m lo SP E a RH CE GL LS -> Hc. cbn [outside].
  destruct Hc as [Hc | [[Hc NS] | (b & Hb & B1 & B2)]].
  - repeat split; lia.
  - unfold ralloc_static in NS.
    unfold MgU.MallocP.RMallocRep.RLIBC, MgU.MallocP.RMallocRep.RCTX, MgU.MallocP.RMallocRep.RERRNO, MgU.MallocP.RMallocRep.RSSP_GUARD, MgU.MallocP.RMallocRep.RGOT_SSP in NS.
    repeat split; lia.
  - pose proof (RHEAP_block_range_proof _ _ _ b RH Hb) as (_ & _ & _ & BR & RI). repeat split; lia.
Qed.

(** Cells at or above [SP] and outside [W] survive [rpres_but]. *)
Lemma rpres_but_rw_cells : forall LB SP W m m' A cs, rpres_but LB SP W m m' -> rw_cells usegs m A cs ->
  SP <= A -> (forall a, A <= a -> outside W a) -> rw_cells usegs m' A cs.
Proof.
  intros LB SP W m m' A cs HP [[Hwf (H0 & H1 & HB)] (W0 & W1 & HW)] HS HO.
  split; [split; [exact Hwf|] |].
  - split; [exact H0|]. split; [exact H1|]. intros i Hi. rewrite <- (HB i Hi). unfold mrd.
    destruct (HP (A + Z.of_nat i) ltac:(lia) ltac:(left; lia) (HO (A + Z.of_nat i) ltac:(lia))) as [E _]. rewrite E. reflexivity.
  - split; [exact W0|]. split; [exact W1|]. intros i Hi.
    destruct (HP (A + i) ltac:(lia) ltac:(left; lia) (HO (A + i) ltac:(lia))) as [_ Wv]. apply Wv. apply HW. exact Hi.
Qed.

(** [GzBridgesF.dec_open_g_Some], here to keep the import light. *)
Lemma fo_dec_open_Some : forall fds ok rsp v, dec_open_g fds ok rsp = Some v ->
  dec_rz fd_ok rsp = Some v
  /\ (v < 0 \/ (v = bv_unsigned (alloc_fd fds) /\ ok = true /\ fd_lookup fds (alloc_fd fds) = None)).
Proof.
  intros fds ok rsp v H. unfold dec_open_g in H. destruct (dec_rz fd_ok rsp) as [v'|]; [|discriminate].
  destruct (v' <? 0) eqn:Hn; cbv iota in H.
  - injection H as <-. split; [reflexivity| left; apply Z.ltb_lt; exact Hn].
  - destruct ok; cbn [andb] in H; [|discriminate].
    destruct (Z.eqb_spec v' (bv_unsigned (alloc_fd fds))) as [Ev|_]; cbn [andb] in H; [|discriminate].
    destruct (fd_lookup fds (alloc_fd fds)); [discriminate|]. injection H as <-.
    split; [reflexivity| right; split; [exact Ev| split; reflexivity]].
Qed.

Section FopenProof.
  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
            (m0 : mem) (st : GSt) (LB : list block) (lo B : Z) (errv : word)
            (wr : bool) (Mo : Z) (mstr mslack : list byte)
            (P : Z) (pb slack : list byte) (spath : list Z).
  Notation usp := (bv_unsigned sp).
  Notation POST := (fopen_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc wr LB lo B m0 st).

  Hypothesis RH : RHEAP (gs_p st) LB m0.
  Hypothesis AUX : rauxv_ok m0 B.
  Hypothesis SPB : usp <= B.
  Hypothesis ST0 : stk usegs m0 lo usp.
  Hypothesis CEIL : alloc_ceiling <= lo.
  Hypothesis GLO : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
  Hypothesis LO : lo <= usp - FOPEN_STACK.
  Hypothesis ERR : rw_cells usegs m0 (errno_addr tp) [C4 errv].
  Hypothesis TP : tp = wz RATP.
  Hypothesis MI0 : mem_inv usegs m0.
  Hypothesis SSP0 : ssp_cells m0 rr_guard.
  Hypothesis MODE : ro_bytes usegs Mo (mstr ++ b8 0 :: mslack).
  Hypothesis MODEOK : mode_ok wr mstr.
  Hypothesis PADM : (- (Mo + Z.of_nat (length mstr) + 1)) mod 8 <= Z.of_nat (length mslack).
  Hypothesis MOLO : 1 <= Mo /\ Mo + Z.of_nat (length mstr) + 1 + Z.of_nat (length mslack) <= lo.
  Hypothesis OFL0 : ofl_cells m0 0.
  Hypothesis SPHI : usp < 2 ^ 64.
  Hypothesis PATH : bytes_at usegs m0 P (pb ++ b8 0 :: slack).
  Hypothesis PNUL : ~ In (b8 0) pb.
  Hypothesis PPAD : (- (P + Z.of_nat (length pb) + 1)) mod 8 <= Z.of_nat (length slack).
  Hypothesis P1 : 1 <= P.
  Hypothesis PSEP : P + Z.of_nat (length pb) + 1 + Z.of_nat (length slack) <= lo \/ usp <= P.
  Hypothesis SPATH : bytes_of spath = pb.

  Local Ltac mode_now :=
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      lazymatch goal with MIx : mem_inv usegs mm |- _ =>
        lazymatch type of MODE with ro_bytes _ _ ?bs =>
          assert (MODEn : bytes_at usegs mm Mo bs);
          [ apply (ro_bytes_at usegs mm Mo bs MIx);
            [ lia
            | destruct MOLO as [_ MH]; pose proof LO as LOx; unfold FOPEN_STACK, FDOPEN_STACK, RMALLOC_STACK in LOx;
              cbn [length app] in MH |- *; lia
            | exact MODE ]
          | ]
        end end end.

  (** the two windows [(lo, usp); errno] against rmalloc's write rule and the auxv cell *)
  Local Ltac fo_wok_ivs :=
    apply Forall_cons; [left; cbn [fst snd]; lia |];
    apply Forall_cons;
      [ right; left;
        unfold MgU.MallocP.RMallocRep.RLIBC, MgU.MallocP.RMallocRep.RCTX, MgU.MallocP.RMallocRep.RSSP_GUARD, MgU.MallocP.RMallocRep.RGOT_SSP;
        cbn [fst snd]; lia |];
    apply Forall_nil.
  Local Ltac fo_aux_ivs :=
    apply Forall_cons; [cbn [fst snd]; unfold RAUXV_CELL; split; lia |];
    apply Forall_cons; [cbn [fst snd]; unfold RAUXV_CELL; split; lia |];
    apply Forall_nil.

  Lemma fopen_main : forall (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    implM usegs (mg_fopen spath wr) st POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz P) (wz Mo) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr Symbols.Ubsan.s_fopen)) fc None m0 (seg_rom usegs)).
  Proof.
    intros until t6.
    destruct SSP0 as [GOT GUARD]. unfold got_ssp, ssp_guard in GOT, GUARD.
    pose proof (rwa_bytes m0 MI0) as RWAB.
    pose proof (bytes_at_bound _ _ _ _ PATH) as PB. rewrite length_app in PB. cbn [length] in PB.
    pose proof MODEOK as MOK. unfold mode_ok in MOK.
    assert (HW : (wr = true /\ (mstr = MODE_W \/ mstr = MODE_WB)) \/ (wr = false /\ mstr = MODE_RB)).
    { destruct wr; [left | right]; split; auto. }
    clear MOK.
    destruct HW as [[EW [EM | EM]] | [EW EM]]; rewrite EW; subst mstr; unfold MODE_W, MODE_WB, MODE_RB in *;
      cbn [app length] in PADM, MOLO.
    all: apply implM_steps.
    all: assert (TPv : bv_unsigned tp = (symaddr (Symbols.Ubsan.s_builtin_tls + 0x24)%Z) + 164) by (rewrite TP; unfold RATP; apply unsigned_lit; lia).
    all: pose proof (munch_refl [(lo, usp); (errno_addr tp, errno_addr tp + 4)] m0) as MU.
    all: pose proof (wmono_refl usegs m0) as WM.
    all: pose proof LO as LO'; unfold FOPEN_STACK, FDOPEN_STACK, RMALLOC_STACK in LO'.
    all: pose proof ST0 as ST; pose proof MI0 as MI; pose proof ERR as ERRs; pose proof OFL0 as [OFLL OFLH].
    all: unfold OFL_LOCK, OFL_HEAD in OFLL, OFLH; cbn [RWA RWA_SLACK map app] in RWAB.
    all: pose proof PATH as PATHc.
    (* release build (mgz-w r5): no __wrap_fopen; the caller enters musl fopen *)
    (* fopen: strchr("rwa", *mode) finds it *)
    all: carve_frame 32%nat ST.
    all: lazymatch goal with H : rw_cells _ _ (usp + -32) _ |- _ => rename H into FRF end.
    all: do 6 zstep8.
    all: mode_now.
    all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (u8ro_read usegs mm Mo _ 0 _ (wz Mo) MODEn eq_refl ltac:(lia)
                    ltac:(unfold wa; rewrite Z.add_0_r; reflexivity)) as RDM end.
    all: do 5 zstep8.
    all: call_sp strchr_spec;
      [ exact ST | exact (RWAB : bytes_at usegs _ _ (RWA ++ b8 0 :: RWA_SLACK)) | exact RWA_nonul
      | vm_compute; congruence | reflexivity | vm_compute; split; congruence | lia | left; cbn; lia | assumption | ].
    all: try clear ST; rename POST into ST.
    all: lazymatch goal with |- context [strchr_res ?A ?s ?c] =>
           let v := eval vm_compute in (strchr_res A s c) in change (strchr_res A s c) with v end.
    all: zstep8. all: first [if_true | if_false]. all: zstep8. all: zstep8.
    (* __fmodeflags(mode) *)
    all: carve_frame 32%nat ST.
    all: lazymatch goal with H : rw_cells _ _ (usp + -64) _ |- _ => rename H into FRM end.
    all: do 8 zstep8.
    all: try clear MODEn RDM. all: mode_now.
    all: call_sp strchr_spec;
      [ exact ST | exact MODEn | nonul_tac | assumption | reflexivity | vm_compute; split; congruence | lia
      | left; cbn [length app] in MOLO |- *; lia | assumption | ].
    all: try clear ST; rename POST into ST.
    all: lazymatch goal with |- context [strchr_res ?A ?s ?c] =>
           let v := eval vm_compute in (strchr_res A s c) in change (strchr_res A s c) with v end.
    all: zstep8. all: first [if_true | if_false].
    all: try clear MODEn. all: mode_now.
    all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (u8ro_read usegs mm Mo _ 0 _ (wz Mo) MODEn eq_refl ltac:(lia)
                    ltac:(unfold wa; rewrite Z.add_0_r; reflexivity)) as RDM end.
    all: do 6 zstep8.
    all: try clear MODEn RDM. all: mode_now.
    all: call_sp strchr_spec;
      [ exact ST | exact MODEn | nonul_tac | assumption | reflexivity | vm_compute; split; congruence | lia
      | left; cbn [length app] in MOLO |- *; lia | assumption | ].
    all: try clear ST; rename POST into ST.
    all: lazymatch goal with |- context [strchr_res ?A ?s ?c] =>
           let v := eval vm_compute in (strchr_res A s c) in change (strchr_res A s c) with v end.
    all: do 5 zstep8.
    all: try clear MODEn. all: mode_now.
    all: call_sp strchr_spec;
      [ exact ST | exact MODEn | nonul_tac | assumption | reflexivity | vm_compute; split; congruence | lia
      | left; cbn [length app] in MOLO |- *; lia | assumption | ].
    all: try clear ST; rename POST into ST.
    all: lazymatch goal with |- context [strchr_res ?A ?s ?c] =>
           let v := eval vm_compute in (strchr_res A s c) in change (strchr_res A s c) with v end.
    all: zstep8.
    all: try clear MODEn. all: mode_now.
    all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (u8ro_read usegs mm Mo _ 0 _ (wz Mo) MODEn eq_refl ltac:(lia)
                    ltac:(unfold wa; rewrite Z.add_0_r; reflexivity)) as RDM end.
    all: do 22 zstep8.
    all: release_frame FRM ST (usp + -32).
    (* the openat: AT_FDCWD, the sealed path, flags | O_LARGEFILE, 0666 *)
    all: do 7 zstep8.
    all: lazymatch goal with |- context [Z_to_bv 64 (Z.lor ?x 32768)] =>
           let v := eval vm_compute in (Z.lor x 32768) in change (Z.lor x 32768) with v end.
    all: apply evt_done; cbv beta.
    all: unfold mg_fopen; apply implM_bind_cps; unfold g_sys_openW; apply implM_get_cps.
    all: lazymatch goal with |- implM _ ?c _ _ _ => let c' := eval cbv beta zeta iota in c in change c with c' end.
    all: rewrite SPATH.
    all: try change (Z.lor FOPEN_W O_LARGEFILE) with 33345. all: try change (Z.lor FOPEN_R O_LARGEFILE) with 32768.
    all: lazymatch goal with |- implM _ (if ?g then _ else _) _ _ _ => destruct g eqn:G; [apply implM_unr|] end.
    all: apply implM_sysk.
    all: step_ecall; split;
      [ unfold open_node;
        lazymatch goal with |- context [Z.ldiff ?f ?g =? 0] =>
          let v := eval vm_compute in (Z.ldiff f g =? 0) in change (Z.ldiff f g =? 0) with v end;
        at_node_red; split_spine;
        first [ reflexivity
              | exact PNUL
              | rewrite unsigned_lit by lia; eassumption
              | rewrite unsigned_lit by lia; apply (bytes_at_prefix_mg _ _ _ slack); rewrite <- app_assoc; eassumption
              | rewrite unsigned_lit by lia;
                pose proof (bytes_at_below _ _ _ _ MI PATH
                  ltac:(intro HnilP; apply (f_equal (@length _)) in HnilP; rewrite length_app in HnilP;
                        cbn [length] in HnilP; lia)) as HupP;
                rewrite length_app in HupP; cbn [length] in HupP; unfold UTOP in HupP; lia ]
      | intros rsp v Hd; apply fo_dec_open_Some in Hd as [Hrz Hv];
        apply dec_rz_Some in Hrz as [(e & -> & -> & He) | (-> & Hok & Hvr)] ].
    (* openat failed: -e *)
    all: lazymatch goal with
         | He : 1 <= ?e <= 4095 |- _ =>
             replace (0 <=? - e) with false by (symmetry; apply Z.leb_gt; lia); apply implM_ret;
             unfold efferr, eff0; sys_nret
         | Hok : fd_ok ?v = true |- _ =>
             unfold fd_ok in Hok; apply andb_true_iff in Hok as [Kv1 Kv2]; apply Z.leb_le in Kv1, Kv2;
             replace (0 <=? v) with true by (symmetry; apply Z.leb_le; lia);
             apply implM_bind_cps; apply implM_upd; unfold eff0; sys_nret
         end.
    all: repeat match goal with |- context [Z_to_bv 64 (Z.lor ?a ?b)] =>
           let v := eval vm_compute in (Z.lor a b) in
           lazymatch v with Z.lor _ _ => fail | _ => change (Z.lor a b) with v end end.
    (* __syscall_ret *)
    all: zstep8.
    all: call_sp sysret_spec; [ exact ST | eassumption | assumption | lia | left; lia | lia | ].
    all: try clear ST; rename PC into ST; rename POST into ERRs.
    all: unfold sysret_val, sysret_errno in *.
    all: lazymatch goal with
         | He : 1 <= ?e <= 4095 |- _ => rewrite (errno_of_errno_ret e) in * by lia
         | Kv2 : ?v <= 4096 |- _ => rewrite (errno_of_lit v) in * by lia
         end.
    all: do 2 zstep8.
    all: try (lazymatch goal with |- context [bv_swrap 32 (?v + 0)] =>
                rewrite (Z.add_0_r v), (swrap32_small v) by lia end).
    all: br_lit.
    all: lazymatch goal with
         | He : 1 <= ?e <= 4095 |- _ =>
             (* openat failed: NULL with errno e *)
             do 8 zstep8; release_frame FRF ST (bv_unsigned sp);
             apply evt_done; cbv beta;
             replace (- e <? 0) with true by (symmetry; apply Z.ltb_lt; lia);
             apply implM_ret; unfold fopen_post; sys_finish;
             try exact ERRs;
             try (eapply rauxv_ok_frame; [exact AUX | exact MU | exact WM |]; fo_aux_ivs);
             try reflexivity;
             try (rewrite Z.opp_involutive; apply ev32_small; lia);
             try (eapply RHEAP_frame_proof; [exact RH | exact MU | exact WM |]; fo_wok_ivs);
             try (split; [exact OFLL | exact OFLH]);
             try (eapply rpres_but_of_munch; [exact MU | exact WM |];
                  intros a Hc _; eapply fo_outside; [exact RH | exact CEIL | exact GLO | lia | lia | exact Hc])
         | Kv2 : ?v <= 4096 |- _ =>
             do 3 zstep8; br_lit; do 3 zstep8;
             apply evt_done; cbv beta; apply implM_ret; apply evt_done; cbv beta;
             replace (v <? 0) with false by (symmetry; apply Z.ltb_ge; lia);
             apply implM_bind_cps
         end.
    (* __fdopen(fd, mode) *)
    all: lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (RHm : RHEAP (gs_p st) LB mm)
        by (eapply RHEAP_frame_proof; [exact RH | exact MU | exact WM |]; fo_wok_ivs);
      assert (AUXm : rauxv_ok mm B) by (eapply rauxv_ok_frame; [exact AUX | exact MU | exact WM |]; fo_aux_ivs)
    end.
    all: destruct (RHEAP_globals_mg _ _ _ RHm) as (_ & GOTm & GUARDm).
    all: assert (Hsp32 : bv_unsigned (wz (usp + -32)) = usp + -32) by (apply unsigned_lit; lia).
    all: eapply implM_mono;
      [ eapply fdopen_proof with (LB := LB) (lo := lo) (B := B) (mslack := mslack);
        [ exact RHm | exact AUXm | rewrite Hsp32; lia | rewrite Hsp32; exact ST | exact CEIL | exact GLO
        | rewrite Hsp32; unfold FDOPEN_STACK, RMALLOC_STACK; lia | exact ERRs | exact TP | assumption
        | split; [exact GOTm | exact GUARDm] | exact MODE | unfold mode_ok, MODE_W, MODE_WB, MODE_RB; auto
        | assumption | lia | cbn [length app] in MOLO |- *; lia | split; [exact OFLL | exact OFLH] | lia
        | reflexivity | reflexivity ]
      | ].
    all: intros o s2' ms2 POSTf.
    all: destruct POSTf as (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & m2 & errv2 & ->
                            & MI2 & ST2 & ERR2 & AUX2 & RP2 & EFD & EFS & EFA & ESO & RES).
    all: rewrite Hsp32 in ST2, RP2.
    all: replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_fopen + 0x94)%Z))) with (wz (symaddr (Symbols.Ubsan.s_fopen + 0x94)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    all: pose proof (rpres_but_rw_cells _ _ _ _ _ _ _ RP2 FRF ltac:(lia)
                       ltac:(intros a Ha; unfold OFL_HEAD; cbn [outside]; split; [lia | exact I])) as FRF2.
    all: clear FRF.
    all: destruct o as [[bp A]|]; cbv beta iota in RES.
    all: apply implM_steps.
    (* __fdopen gave the FILE: return it *)
    all: lazymatch goal with
         | RES : _ /\ _ /\ _ /\ _ |- _ =>
             destruct RES as (RHA & RBR & OFLA & FILEX);
             pose proof RBR as (RA0 & _ & _ & RAC & _); change (gaddr (bp, A)) with A in *;
             zstep8; if_cases K; zify_cond K; [| exfalso; unfold FILE_BLOCK in RAC; change 18446744073709551615 with (Z.ones 64) in K; rewrite Z.land_ones, Z.mod_small in K by lia; lia];
             do 6 zstep8; release_frame FRF2 ST2 (bv_unsigned sp);
             apply evt_done; cbv beta; apply implM_ret; unfold fopen_post; sys_finish;
             try exact ERR2; try exact AUX2; try exact EFA; try exact ESO; try reflexivity; try lia;
             try exact RHA; try exact RBR; try exact OFLA;
             try (eapply rpres_but_munch_then; [exact MU | exact WM | exact RP2 | lia |];
                  intros a Hc; eapply fo_outside; [exact RH | exact CEIL | exact GLO | lia | lia | exact Hc]);
             try exact FILEX
         | _ => idtac
         end.
    (* NULL: close(fd), then NULL with malloc's errno *)
    all: zstep8.
    all: br_lit.
    all: do 3 zstep8.
    all: lazymatch goal with |- context [Z.land ?v 2147483647] =>
           replace (Z.land v 2147483647) with v
             by (change 2147483647 with (Z.ones 31); rewrite Z.land_ones, Z.mod_small by lia; reflexivity) end.
    all: apply evt_done; cbv beta.
    all: apply implM_bind_cps; unfold g_sys_close.
    all: lazymatch goal with Kv1 : 3 <= ?v |- _ =>
           replace (v =? -1) with false by (symmetry; apply Z.eqb_neq; lia);
           replace (fd_rangeb v) with true
             by (symmetry; unfold fd_rangeb; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia) end.
    all: lazymatch goal with |- implM _ ?c _ _ _ =>
           let c' := eval cbv beta zeta iota delta [orb] in c in change c with c' end.
    all: apply implM_sysk.
    all: step_ecall; split;
      [ at_node_red; split_spine; try reflexivity; lia
      | intros rsp r Hd; apply dec_rz_Some in Hd as [(e2 & -> & -> & He2) | (-> & Hz & _)];
        [ replace (- e2 =? 0) with false by (symmetry; apply Z.eqb_neq; lia); apply implM_ret;
          unfold efferr, eff0; sys_nret
        | unfold zero_ok in Hz; apply Z.eqb_eq in Hz; subst r; cbv beta iota;
          replace (0 =? 0) with true by reflexivity;
          apply implM_bind_cps; apply implM_upd; unfold eff0; sys_nret ] ].
    all: do 8 zstep8.
    all: release_frame FRF2 ST2 (bv_unsigned sp).
    all: apply evt_done; cbv beta.
    all: try (apply implM_ret; apply evt_done; cbv beta).
    all: lazymatch goal with ERR2 : rw_cells _ _ _ [C4 ?ev] |- _ => eapply implM_pick_z with (a := ev32 ev) end.
    all: apply implM_ret; unfold fopen_post; sys_finish.
    all: try exact ERR2. all: try exact AUX2. all: try exact EFA. all: try exact ESO. all: try reflexivity.
    all: try exact (proj1 RES). all: try exact (proj2 RES).
    all: try (eapply rpres_but_munch_then; [exact MU | exact WM | exact RP2 | lia |];
              intros a Hc; eapply fo_outside; [exact RH | exact CEIL | exact GLO | lia | lia | exact Hc]).
  Qed.

End FopenProof.

Definition fopen_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : GSt) (LB : list block) (lo B : Z) (errv : word)
         (wr : bool) (Mo : Z) (mstr mslack : list byte) (P : Z) (pb slack : list byte) (spath : list Z),
    RHEAP (gs_p st) LB m -> rauxv_ok m B -> bv_unsigned sp <= B ->
    stk usegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo -> lo <= bv_unsigned sp - FOPEN_STACK ->
    rw_cells usegs m (errno_addr tp) [C4 errv] -> tp = Z_to_bv 64 RATP -> mem_inv usegs m -> ssp_cells m rr_guard ->
    ro_bytes usegs Mo (mstr ++ b8 0 :: mslack) -> mode_ok wr mstr ->
    (- (Mo + Z.of_nat (length mstr) + 1)) mod 8 <= Z.of_nat (length mslack) ->
    1 <= Mo -> Mo + Z.of_nat (length mstr) + 1 + Z.of_nat (length mslack) <= lo ->
    ofl_cells m 0 ->
    bytes_at usegs m P (pb ++ b8 0 :: slack) -> ~ In (b8 0) pb ->
    (- (P + Z.of_nat (length pb) + 1)) mod 8 <= Z.of_nat (length slack) -> 1 <= P ->
    (P + Z.of_nat (length pb) + 1 + Z.of_nat (length slack) <= lo \/ bv_unsigned sp <= P) ->
    bytes_of spath = pb ->
    a0 = Z_to_bv 64 P -> a1 = Z_to_bv 64 Mo ->
    implM usegs (mg_fopen spath wr) st
      (fopen_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc wr LB lo B m st)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (symaddr Symbols.Ubsan.s_fopen)) fc None m (seg_rom usegs)).

Theorem fopen_proof : fopen_stmt.
Proof.
  unfold fopen_stmt. intros until spath.
  intros RH AUX SPB ST CEIL GLO LO ERR TP MI SSP MODE MODEOK PADM MO1 MO2 OFL PATH PNUL PPAD P1 PSEP SPATH -> ->.
  pose proof (bv_unsigned_in_range 64 sp) as SPHI. unfold bv_modulus in SPHI. cbn in SPHI.
  eapply fopen_main; try eassumption; lia.
Qed.

End WithCeiling.
