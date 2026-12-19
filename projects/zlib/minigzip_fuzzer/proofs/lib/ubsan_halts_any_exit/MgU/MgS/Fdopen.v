(** * MgS.Fdopen —         (minigzip S2, 2026-11-03): musl's __fdopen (0x27e08) with __ofl_add (0x28918), against
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
    [GzStdioMg.mg_fdopen].

    malloc(1264) by [MgU.MallocP.RMalloc_iface.rmalloc_stmt] (lifted to [GSt]); memset of the 232-byte FILE head;
    flags F_NORD ("w", "wb") or F_NOWR ("rb"); for a writable FILE the TIOCGWINSZ ioctl ([Lib.Nodes] NIoctlF);
    the lock word -1 when libc.threaded is 0, else left 0 (the byte is not pinned by any invariant, so both);
    __ofl_add makes the FILE the head of the (empty) open-file list. *)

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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgS Require Import MKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FileCells.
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

Definition OFL_LOCK : Z := (symaddr Symbols.Ubsan.s_ofl_lock).
Definition OFL_HEAD : Z := (symaddr Symbols.Ubsan.s_ofl_head).
Definition RTHREADED : Z := (symaddr (Symbols.Ubsan.s___libc + 0x1)%Z).
Definition FDOPEN_STACK : Z := 64 + RMALLOC_STACK.

(** The open-file list: its lock word free, its head [h]. *)
Definition ofl_cells (m : mem) (h : Z) : Prop :=
  rw_cells usegs m OFL_LOCK [C4 (wz 0)] /\ rw_cells usegs m OFL_HEAD [C8 (wz h)].

(** "rwa\0" at 0x10802, then the two bytes "in" up to the next aligned word (strchr reads words). *)
Definition RWA : list byte := map b8 [114; 119; 97].
Definition RWA_SLACK : list byte := map b8 [105; 110; 118; 97; 108; 105].

Lemma rwa_bytes : forall m, mem_inv usegs m -> bytes_at usegs m (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x56b)%Z) (RWA ++ b8 0 :: RWA_SLACK).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI | lia | cbn; lia |].
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.

Lemma RWA_nonul : ~ In (b8 0) RWA.
Proof.
  unfold RWA. cbn [map In]. intros H. repeat destruct H as [H|H]; try contradiction;
    apply (f_equal (@bv_unsigned 8)) in H; vm_compute in H; discriminate.
Qed.

(** The mode strings the harness passes. *)
Definition MODE_W : list byte := [b8 119].
Definition MODE_WB : list byte := [b8 119; b8 98].
Definition MODE_RB : list byte := [b8 114; b8 98].
Definition mode_ok (wr : bool) (s : list byte) : Prop :=
  if wr then s = MODE_W \/ s = MODE_WB else s = MODE_RB.

(** Every byte of the writable data segment reads (the overlay or the image's initial byte). *)
Lemma thr_readable : forall m, exists b, mrd usegs m (wa RTHREADED) = Some b.
Proof.
  intros m. unfold mrd. destruct (m (wa RTHREADED)) as [b|]; [eexists; reflexivity|].
  eexists. vm_compute. reflexivity.
Qed.

Lemma thr_byte : forall m, exists b, bytes_at usegs m RTHREADED [b].
Proof.
  intros m. destruct (thr_readable m) as [b Hb]. exists b.
  split; [unfold RTHREADED; lia|]. split; [cbn [length]; unfold RTHREADED; lia|].
  intros i Hi. destruct i as [|i]; [|cbn [length] in Hi; lia].
  cbn [Z.of_nat nth_error]. rewrite Z.add_0_r. exact Hb.
Qed.

Lemma ioctl_resW_cases : forall s fd, ioctl_resW s fd = -9 \/ ioctl_resW s fd = -25.
Proof. intros s fd. unfold ioctl_resW. destruct (gfd s fd); [right | left]; reflexivity. Qed.

(** The fast stepper leaves an 8-byte store of a literal register as [Z_to_le_bytes 8 z]; recast it as [le8]
    and settle the memory. *)
Local Ltac lit8_fix :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m ?a (Z_to_le_bytes 8 ?z)) _) =>
      is_Zlit z;
      change (write_to_mem m a (Z_to_le_bytes 8 z)) with (write_to_mem m a (le8 (wz z))); mem_after_store
  | _ => idtac
  end.
Local Ltac zstep8 := zstep; lit8_fix.

Local Ltac unf_statics := try unfold MgU.MallocP.RMallocRep.RLIBC; try unfold MgU.MallocP.RMallocRep.RCTX; try unfold MgU.MallocP.RMallocRep.RERRNO;
  try unfold MgU.MallocP.RMallocRep.RSSP_GUARD; try unfold MgU.MallocP.RMallocRep.RGOT_SSP.

Local Ltac nonul_tac := let H := fresh in intros H; cbn [In] in H; repeat destruct H as [H|H]; try contradiction;
  apply (f_equal (@bv_unsigned 8)) in H; vm_compute in H; discriminate.

Local Ltac forall_ivs tac := apply Forall_forall; intros iv Hiv; cbn in Hiv;
  repeat (destruct Hiv as [<- | Hiv]; [tac|]); try contradiction.

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** Client memory (rmalloc's sense) outside [W] is kept. *)
Definition rpres_but (LB : list block) (SP : Z) (W : list (Z * Z)) (m m' : mem) : Prop :=
  forall a, 0 <= a < 2 ^ 64 -> rclient_addr LB SP a -> outside W a ->
    m' (wa a) = m (wa a) /\ (wview usegs m (wa a) <> None -> wview usegs m' (wa a) <> None).

Lemma rpres_but_of_pres : forall LB SP SP' W m m', rheap_pres LB SP' m m' -> SP' <= SP -> rpres_but LB SP W m m'.
Proof.
  intros LB SP SP' W m m' H HS a Ha Hc _. apply H; [exact Ha|].
  destruct Hc as [Hc|Hc]; [left; lia| right; exact Hc].
Qed.

(** A frame's own writes, below [SP] and above [lo], miss every client address (rmalloc's sense). *)
Lemma rpres_but_frame : forall s LB lo SP m1 m2 m3 W,
  RHEAP s LB m1 -> alloc_ceiling <= lo -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo ->
  munch [(lo, SP)] m1 m2 -> wmono usegs m1 m2 ->
  rpres_but LB SP W m2 m3 -> rpres_but LB SP W m1 m3.
Proof.
  intros s LB lo SP m1 m2 m3 W RH CE GL MU WM P a Ha Hc Hout.
  destruct (P a Ha Hc Hout) as [E Wv].
  assert (Hm : m2 (wa a) = m1 (wa a)).
  { apply MU. unfold wa. rewrite unsigned_lit by lia. cbn [outside]. split; [|exact I]. intros [H1 H2].
    destruct Hc as [Hc|[(Hc & _)|(b & Hb & B1 & B2)]]; [lia| lia|].
    destruct (RHEAP_block_range_proof _ _ _ _ RH Hb) as (_ & _ & _ & HB & _). lia. }
  split; [rewrite E; exact Hm|]. intros Hv. apply Wv. apply WM. exact Hv.
Qed.

Lemma fd_wr_at_split : forall m a n1 n2, 0 <= n1 -> 0 <= n2 ->
  wr_at usegs m a (n1 + n2) -> wr_at usegs m a n1 /\ wr_at usegs m (a + n1) n2.
Proof.
  intros m a n1 n2 H1 H2. unfold wr_at. intros (Ha & Hb & H). repeat split; try lia.
  - intros i Hi. apply H. lia.
  - intros i Hi. replace (a + n1 + i) with (a + (n1 + i)) by lia. apply H. lia.
Qed.

Lemma fd_cells_app : forall m A l1 l2,
  rw_cells usegs m A (l1 ++ l2) -> rw_cells usegs m A l1 /\ rw_cells usegs m (A + Z.of_nat (cells_size l1)) l2.
Proof.
  intros m A l1 l2. unfold rw_cells, cells_at. rewrite cells_wf_app, cells_bytes_app, cells_size_app, Nat2Z.inj_add.
  intros (([W1 W2] & BY) & WR).
  rewrite bytes_at_app in BY. destruct BY as [B1 B2]. rewrite (cells_bytes_length l1 W1) in B2.
  apply fd_wr_at_split in WR; [| lia| lia]. destruct WR as [R1 R2].
  split; (split; [split|]); assumption.
Qed.

(** The fresh block as the FILE head and the rest. *)
Lemma fd_block_split : forall m A junk, rw_cells usegs m A [CB 1264 junk] ->
  rw_cells usegs m A [CB 232 (firstn 232 junk)] /\ rw_cells usegs m (A + 232) [CB 1032 (firstn 1032 (skipn 232 junk))].
Proof.
  intros m A junk H.
  pose proof (rw_cells_split_CB usegs m A [] 1264 junk [] [232%nat; 1032%nat] H eq_refl) as H2.
  cbn [app mk_CB_cells] in H2. change [CB 232 (firstn 232 junk); CB 1032 (firstn 1032 (skipn 232 junk))]
    with ([CB 232 (firstn 232 junk)] ++ [CB 1032 (firstn 1032 (skipn 232 junk))]) in H2.
  destruct (fd_cells_app _ _ _ _ H2) as [P1 P2]. split; [exact P1|]. exact P2.
Qed.

Lemma fd_recast : forall m A cs cs', rw_cells usegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells usegs m A cs'.
Proof.
  intros m A cs cs' [[Hwf Hb] Hw] Hwf' Hbs. split; [split; [exact Hwf'| rewrite Hbs; exact Hb]|].
  rewrite <- (cells_bytes_length cs' Hwf'), Hbs, (cells_bytes_length cs Hwf). exact Hw.
Qed.

(** rmalloc's preservation, then writes inside [Wa] only: client memory outside [W] is kept when [Wa] misses
    every client address outside [W]. *)
Lemma rpres_but_munch : forall LB SP SP' W Wa m1 m2 m3,
  rheap_pres LB SP' m1 m2 -> SP' <= SP -> munch Wa m2 m3 -> wmono usegs m2 m3 ->
  (forall a, rclient_addr LB SP a -> outside W a -> outside Wa a) ->
  rpres_but LB SP W m1 m3.
Proof.
  intros LB SP SP' W Wa m1 m2 m3 HP HS MU WM HO a Ha Hc Hout.
  assert (Hc' : rclient_addr LB SP' a) by (destruct Hc as [Hc|Hc]; [left; lia | right; exact Hc]).
  destruct (HP a Ha Hc') as [E Wv].
  assert (Hm : m3 (wa a) = m2 (wa a)).
  { apply MU. unfold wa. rewrite unsigned_lit by lia. apply HO; assumption. }
  split; [rewrite Hm; exact E|]. intros Hv. apply WM. apply Wv. exact Hv.
Qed.

(** A fresh block misses every older block. *)
Lemma rheap_new_block_disjoint : forall s LB m bp A n b, RHEAP s ((bp, A, n) :: LB) m -> In b LB ->
  blk_addr b + blk_size b <= A \/ A + n <= blk_addr b.
Proof.
  intros s LB m bp A n b RH Hb.
  pose proof (RHEAP_blocks_nodup_proof _ _ _ RH) as ND. cbn [map] in ND.
  apply NoDup_cons_iff in ND as [NI _]. change (blk_id (bp, A, n)) with bp in NI.
  assert (NE : blk_id b <> bp) by (intros E; apply NI; rewrite <- E; apply in_map; exact Hb).
  destruct (RHEAP_blocks_disjoint_proof _ _ _ b (bp, A, n) RH (or_intror Hb) (or_introl eq_refl) NE) as [H|H];
    cbn [blk_addr blk_size fst snd] in H; lia.
Qed.

(** __fdopen's writes: the new FILE block, the stack below [SP], the open-file list head. *)
Lemma fd_outside : forall LB A lo SP s m bp a,
  RHEAP s ((bp, A, 1264) :: LB) m -> alloc_ceiling <= lo -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo -> A + 1264 <= lo -> lo <= SP ->
  rclient_addr LB SP a -> outside [(OFL_HEAD, OFL_HEAD + 8)] a ->
  outside [(A, A + 1264); (lo, SP); ((symaddr Symbols.Ubsan.s_ofl_head), 399256)] a.
Proof.
  intros LB A lo SP s m bp a RH CE GL HA LS Hc Ho. unfold OFL_HEAD in Ho. cbn [outside] in *. destruct Ho as [Ho _].
  pose proof (RHEAP_block_range_proof _ _ _ (bp, A, 1264) RH (or_introl eq_refl)) as (_ & _ & _ & _ & RAI).
  cbn [blk_addr blk_size fst snd] in RAI.
  destruct Hc as [Hc | [[Hc _] | (b & Hb & B1 & B2)]].
  - repeat split; lia.
  - repeat split; lia.
  - pose proof (rheap_new_block_disjoint _ _ _ _ _ _ _ RH Hb) as D.
    pose proof (RHEAP_block_range_proof _ _ _ b RH (or_intror Hb)) as (_ & _ & _ & BR & _).
    repeat split; lia.
Qed.

(** memset's 232 zero bytes in the FILE's field shape. *)
Definition fz_cells : list cell :=
  [C4 (wz 0); C4 (wz 0); C8 (wz 0); C8 (wz 0); C8 (wz 0); C8 (wz 0); C8 (wz 0); C8 (wz 0); C8 (wz 0);
   C8 (wz 0); C8 (wz 0); C8 (wz 0); C8 (wz 0); C8 (wz 0); C8 (wz 0); C8 (wz 0);
   C4 (wz 0); C4 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); CB 80 (repeat (b8 0) 80)].

Lemma fz_cells_of : forall m A, rw_cells usegs m A [CB 232 (repeat (b8 0) 232)] -> rw_cells usegs m A fz_cells.
Proof.
  intros m A H. eapply fd_recast; [exact H | | vm_compute; reflexivity].
  cbn [fz_cells cells_wf cell_wf]. repeat split; try (rewrite repeat_length; reflexivity).
Qed.

Lemma RHEAP_globals_mg : forall s LB m, RHEAP s LB m ->
  rw_cells usegs m RNEED_LOCKS [C1 (b8 0)] /\ rw_cells usegs m RGOT_SSP [C8 (wz RSSP_GUARD)]
  /\ rw_cells usegs m RSSP_GUARD [C8 rr_guard].
Proof.
  intros s LB m (st0 & LB0 & _ & _ & MR & _). destruct MR as (_ & _ & G & _).
  destruct G as (G1 & G2 & G3 & G4 & G5). split; [exact G2|]. split; [exact G4| exact G5].
Qed.

Definition fdopen_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (fd : Z) (wr : bool) (LB : list block) (lo B : Z) (m : mem) (st : GSt)
    : option gptr -> GSt -> machine_state -> Prop :=
  fun r st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) (errv' : word),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (match r with Some p => gaddr p | None => 0 end)) a1 a2 a3 a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp)
    /\ rw_cells usegs m' (errno_addr tp) [C4 errv'] /\ rauxv_ok m' B
    /\ rpres_but LB (bv_unsigned sp) [(OFL_HEAD, OFL_HEAD + 8)] m m'
    /\ gs_fds st' = gs_fds st /\ gs_fs st' = gs_fs st
    /\ ps_fa (gs_p st') = ps_fa (gs_p st) /\ ps_so (gs_p st') = ps_so (gs_p st)
    /\ match r with
       | None => RHEAP (gs_p st') LB m' /\ ofl_cells m' 0
       | Some p =>
           RHEAP (gs_p st') ((fst p, gaddr p, FILE_BLOCK) :: LB) m' /\ rblock_range (gaddr p) FILE_BLOCK
           /\ ofl_cells m' (gaddr p)
           /\ exists (lk : Z) (junk : list byte), (lk = -1 \/ lk = 0)
              /\ rw_cells usegs m' (gaddr p)
                   (ffile_cells (gaddr p) (wz (if wr then 4 else 8)) 0 0 0 0 0 fd (wz 0) lk (-1))
              /\ rw_cells usegs m' (gaddr p + 232) [CB 1032 junk]
       end.

Section FdopenProof.
  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
            (m0 : mem) (st : GSt) (LB : list block) (lo B : Z) (errv : word)
            (fd : Z) (wr : bool) (Mo : Z) (mstr mslack : list byte).
  Notation usp := (bv_unsigned sp).
  Notation POST := (fdopen_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc fd wr LB lo B m0 st).

  Hypothesis RH : RHEAP (gs_p st) LB m0.
  Hypothesis AUX : rauxv_ok m0 B.
  Hypothesis SPB : usp <= B.
  Hypothesis ST0 : stk usegs m0 lo usp.
  Hypothesis CEIL : alloc_ceiling <= lo.
  Hypothesis GLO : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
  Hypothesis LO : lo <= usp - FDOPEN_STACK.
  Hypothesis ERR : rw_cells usegs m0 (errno_addr tp) [C4 errv].
  Hypothesis TP : tp = wz RATP.
  Hypothesis MI0 : mem_inv usegs m0.
  Hypothesis SSP0 : ssp_cells m0 rr_guard.
  Hypothesis MODE : ro_bytes usegs Mo (mstr ++ b8 0 :: mslack).
  Hypothesis MODEOK : mode_ok wr mstr.
  Hypothesis PADM : (- (Mo + Z.of_nat (length mstr) + 1)) mod 8 <= Z.of_nat (length mslack).
  Hypothesis MOLO : 1 <= Mo /\ Mo + Z.of_nat (length mstr) + 1 + Z.of_nat (length mslack) <= lo.
  Hypothesis OFL0 : ofl_cells m0 0.
  Hypothesis FD : 3 <= fd < 2 ^ 31.
  Hypothesis SPHI : usp < 2 ^ 64.

  Local Ltac mode_now :=
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      lazymatch goal with MIx : mem_inv usegs mm |- _ =>
        lazymatch type of MODE with ro_bytes _ _ ?bs =>
          assert (MODEn : bytes_at usegs mm Mo bs);
          [ apply (ro_bytes_at usegs mm Mo bs MIx);
            [ lia
            | destruct MOLO as [_ MH]; pose proof LO as LOx; unfold FDOPEN_STACK, RMALLOC_STACK in LOx;
              cbn [length app] in MH |- *; lia
            | exact MODE ]
          | ]
        end end end.

  Lemma fdopen_main : forall (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    implM usegs (mg_fdopen fd wr) st POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz fd) (wz Mo) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr Symbols.Ubsan.s___fdopen)) fc None m0 (seg_rom usegs)).
  Proof.
    intros until t6.
    destruct SSP0 as [GOT GUARD]. unfold got_ssp, ssp_guard in GOT, GUARD.
    pose proof (rwa_bytes m0 MI0) as RWAB.
    pose proof (ro_bytes_at usegs m0 Mo (mstr ++ b8 0 :: mslack) MI0 ltac:(lia) ltac:(destruct MOLO as [_ MH]; rewrite length_app; cbn [length]; pose proof LO as LOx; unfold FDOPEN_STACK, RMALLOC_STACK in LOx; lia) MODE) as MODEc0.
    pose proof (bytes_at_bound _ _ _ _ MODEc0) as MB. rewrite length_app in MB. cbn [length] in MB.
    pose proof MODEOK as MOK. unfold mode_ok in MOK.
    assert (HW : (wr = true /\ (mstr = MODE_W \/ mstr = MODE_WB)) \/ (wr = false /\ mstr = MODE_RB)).
    { destruct wr; [left | right]; split; auto. }
    clear MOK.
    pose proof MODEc0 as MODEc.
    destruct HW as [[EW [EM | EM]] | [EW EM]]; rewrite EW; subst mstr; unfold MODE_W, MODE_WB, MODE_RB in *;
      cbn [app length] in MODEc, MB, PADM, MOLO.
    all: unfold mg_fdopen; apply implM_bind_cps; unfold g_malloc; apply implM_bind_cps; apply implM_lift.
    all: apply implM_steps.
    all: pose proof (munch_refl [(lo, usp)] m0) as MU; pose proof (wmono_refl usegs m0) as WM.
    all: pose proof LO as LO'; unfold FDOPEN_STACK, RMALLOC_STACK in LO'.
    all: pose proof ST0 as ST; pose proof MI0 as MI; pose proof ERR as ERRc; pose proof OFL0 as [OFLL OFLH].
    all: rewrite TP in ERRc; unfold errno_addr in ERRc; rewrite unsigned_lit in ERRc by (unfold RATP; lia);
      unfold RATP in ERRc; cbn in ERRc.
    all: unfold OFL_LOCK, OFL_HEAD in OFLL, OFLH; cbn [RWA RWA_SLACK map app] in RWAB.
    all: carve_frame 64%nat ST.
    all: do 11 zstep.
    all: lazymatch goal with H : bytes_at usegs ?mm Mo _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (u8ro_read usegs mm Mo _ 0 _ (wz Mo) H eq_refl ltac:(lia)
                    ltac:(unfold wa; rewrite Z.add_0_r; reflexivity)) as RDM
    end.
    all: do 5 zstep.
    all: call_sp strchr_spec;
      [ exact ST | exact (RWAB : bytes_at usegs _ _ (RWA ++ b8 0 :: RWA_SLACK)) | exact RWA_nonul
      | vm_compute; congruence | reflexivity | vm_compute; split; congruence | lia | left; cbn; lia | exact MI | ].
    all: try clear ST; rename POST into ST.
    all: lazymatch goal with |- context [strchr_res ?A ?s ?c] =>
           let v := eval vm_compute in (strchr_res A s c) in change (strchr_res A s c) with v end.
    all: zstep. all: if_false. all: zstep. all: zstep.
    (* malloc(1264) *)
    all: apply evt_done.
    all: assert (Hsp64 : bv_unsigned (wz (usp + -64)) = usp + -64) by (apply unsigned_lit; lia).
    all: eapply implM_mono;
      [ eapply rmalloc_spec with (s := gs_p st) (LB := LB) (n := FILE_BLOCK) (lo := lo) (B := B) (errv := errv);
        [ eapply RHEAP_frame_proof; [exact RH | exact MU | exact WM |];
          forall_ivs ltac:(left; cbn; lia)
        | eapply rauxv_ok_frame; [exact AUX | exact MU | exact WM |];
          forall_ivs ltac:(cbn; split; [lia | right; unfold RAUXV_CELL; lia])
        | rewrite Hsp64; lia | rewrite Hsp64; exact ST | exact CEIL | rewrite Hsp64; unfold RMALLOC_STACK; lia
        | rewrite TP; unfold errno_addr; rewrite unsigned_lit by (unfold RATP; lia); unfold RATP; exact ERRc
        | assumption | exact TP | reflexivity | unfold FILE_BLOCK; lia ]
      | ].
    all: intros r p1 ms1 POSTm.
    all: destruct POSTm as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & mA & errvA &
                            -> & MIA & STA & ERRA & AUXA & PRESA & EFA & ESO & RES).
    all: rewrite Hsp64 in PRESA, STA.
    all: pose proof (rheap_pres_rw_cells _ _ _ _ _ _ PRESA FR ltac:(left; lia)) as FRA.
    all: pose proof (rheap_pres_rw_cells _ _ _ _ _ _ PRESA OFLL
                       ltac:(right; left; unf_statics; cbn; lia)) as OFLLA.
    all: pose proof (rheap_pres_rw_cells _ _ _ _ _ _ PRESA OFLH
                       ltac:(right; left; unf_statics; cbn; lia)) as OFLHA.
    all: replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_fdopen + 0x4c)%Z))) with (wz (symaddr (Symbols.Ubsan.s_fdopen + 0x4c)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    all: destruct r as [bp|]; cbv beta iota in RES.
    (* malloc gave NULL: __fdopen returns 0 *)
    all: lazymatch type of RES with ex _ => shelve | _ => idtac end.
    all: destruct RES as [-> RHA].
    all: apply implM_ret; apply evt_done; apply implM_ret.
    all: destruct (RHEAP_globals_mg _ _ _ RHA) as (_ & GOTA & GUARDA);
      unfold MgU.MallocP.RMallocRep.RGOT_SSP, MgU.MallocP.RMallocRep.RSSP_GUARD in GOTA, GUARDA.
    all: zstep. all: if_true. all: do 3 zstep. all: if_refl. all: do 7 zstep.
    all: release_frame FRA STA (bv_unsigned sp).
    all: unfold fdopen_post; sys_finish.
    all: try exact ERRA.
    all: try (eapply rpres_but_frame; [exact RH | exact CEIL | exact GLO | exact MU | exact WM |];
              eapply rpres_but_of_pres; [exact PRESA | lia]).
    all: try reflexivity.
    all: try exact EFA. all: try exact ESO.
    all: try (split; [exact RHA | split; assumption]).
    all: try (split; [exact OFLLA | exact OFLHA]).
    Unshelve.
    (* malloc gave a block *)
    all: destruct RES as (A & bjunk & -> & RBR & RHA & CBA & _).
    all: rewrite TP in ERRA; unfold errno_addr in ERRA; rewrite unsigned_lit in ERRA by (unfold RATP; lia);
      unfold RATP in ERRA; cbn in ERRA.
    all: eapply implM_pick_z with (a := A). all: apply implM_ret. all: apply evt_done.
    all: pose proof RBR as (RA0 & RA16 & _ & RAC & RAI).
    all: unfold FILE_BLOCK in RBR, RHA, CBA, RAC, RAI. all: cbn [Z.to_nat] in CBA.
    all: destruct (fd_block_split _ _ _ CBA) as [HD TL]. all: clear CBA.
    all: destruct (RHEAP_globals_mg _ _ _ RHA) as (NLA & GOTA & GUARDA);
      unfold MgU.MallocP.RMallocRep.RGOT_SSP, MgU.MallocP.RMallocRep.RSSP_GUARD, MgU.MallocP.RMallocRep.RNEED_LOCKS in GOTA, GUARDA, NLA.
    all: apply implM_steps.
    all: assert (RA64 : A + 1264 <= lo) by lia.
    all: pose proof (munch_refl [(A, A + 1264); (lo, usp); ((symaddr Symbols.Ubsan.s_ofl_head), 399256)] mA) as MUa.
    all: pose proof (wmono_refl usegs mA) as WMa.
    all: zstep. all: if_cases K; zify_cond K; [exfalso; rewrite ?unsigned_lit in K by lia; lia|].
    all: do 4 zstep.
    (* memset(f, 0, 232) *)
    all: eapply evt_cut; [eapply memset_callZ; [exact HD | assumption | lia | lia | lia | lia] |].
    all: intros msm (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & mM & -> & MUM & WMM & MIM & FZ0).
    all: pose proof (stk_transport_disjoint _ _ _ _ _ _ STA MUM WMM ltac:(cbn; split; [lia | exact I])) as STM.
    all: lazymatch type of MUM with munch _ ?m1 ?m2 => transport_after_call usegs m1 m2 MUM WMM end.
    all: clear STA MUM WMM.
    all: replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_fdopen + 0x60)%Z))) with (wz (symaddr (Symbols.Ubsan.s_fdopen + 0x60)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    all: cbn [Z.to_nat] in FZ0; rewrite Z.mod_0_l in FZ0 by lia; apply fz_cells_of in FZ0; rename FZ0 into FZ.
    all: unfold fz_cells in FZ.
    (* strchr(mode, '+'): none *)
    all: do 3 zstep.
    all: mode_now.
    all: eapply evt_cut;
      [ eapply strchr_spec;
        [ rewrite Hsp64; exact STM | exact MODEn | nonul_tac | assumption | reflexivity
        | vm_compute; split; congruence | rewrite Hsp64; lia
        | left; rewrite Hsp64; cbn [length app] in MOLO |- *; lia | assumption ]
      | ].
    all: intros mss (w0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & w8 & w9 & w10 & w11 & w12 & w13 & mS & -> & MUS & WMS & MIS & STS).
    all: lazymatch type of MUS with munch _ ?m1 ?m2 => transport_after_call usegs m1 m2 MUS WMS end.
    all: try clear MUS WMS. all: try clear MODEn. all: try clear STM. all: rewrite Hsp64 in STS.
    all: replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_fdopen + 0x6c)%Z))) with (wz (symaddr (Symbols.Ubsan.s_fdopen + 0x6c)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    all: lazymatch goal with |- context [strchr_res ?A ?s ?c] =>
           let v := eval vm_compute in (strchr_res A s c) in change (strchr_res A s c) with v end.
    (* bnez a0 (no '+'); flags from *mode *)
    all: zstep. all: try if_false.
    all: mode_now.
    all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (u8ro_read usegs mm Mo _ 0 _ (wz Mo) MODEn eq_refl ltac:(lia)
                    ltac:(unfold wa; rewrite Z.add_0_r; reflexivity)) as RDM2 end.
    all: zstep. all: zstep. all: zstep.
    all: first [if_true | if_false].
    all: repeat ((let symaddr_p1 := constr:(symaddr Symbols.Ubsan.s_strchr) in lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 symaddr_p1) _ _ _ _) => fail | _ => zstep end)).
    (* strchr(mode, 'e'): none *)
    all: try clear MODEn. all: mode_now.
    all: eapply evt_cut;
      [ eapply strchr_spec;
        [ rewrite Hsp64; exact STS | exact MODEn | nonul_tac | assumption | reflexivity
        | vm_compute; split; congruence | rewrite Hsp64; lia
        | left; rewrite Hsp64; cbn [length app] in MOLO |- *; lia | assumption ]
      | ].
    all: intros mss2 (v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & v8 & v9 & v10 & v11 & v12 & v13 & mS2 & -> & MUS2 & WMS2 & MIS2 & STS2).
    all: lazymatch type of MUS2 with munch _ ?m1 ?m2 => transport_after_call usegs m1 m2 MUS2 WMS2 end.
    all: try clear MUS2 WMS2. all: try clear MODEn. all: try clear STS. all: rewrite Hsp64 in STS2.
    all: replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_fdopen + 0xb0)%Z))) with (wz (symaddr (Symbols.Ubsan.s_fdopen + 0xb0)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    all: lazymatch goal with |- context [strchr_res ?A ?s ?c] =>
           let v := eval vm_compute in (strchr_res A s c) in change (strchr_res A s c) with v end.
    (* beqz a0 (no 'e') -> 0x27ed0; *mode = 'a'? no -> 0x27f1c *)
    all: zstep. all: first [if_true | if_false].
    all: try clear RDM2. all: try clear MODEn. all: mode_now.
    all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (u8ro_read usegs mm Mo _ 0 _ (wz Mo) MODEn eq_refl ltac:(lia)
                    ltac:(unfold wa; rewrite Z.add_0_r; reflexivity)) as RDM3 end.
    all: zstep. all: zstep. all: zstep. all: first [if_true | if_false].
    (* lw flags; buf = f+240, buf_size = 1024, fd, lbf = -1; flags & F_NOWR *)
    all: do 10 zstep8.
    all: first [if_true | if_false].
    (* a writable FILE: ioctl(fd, TIOCGWINSZ, sp+8), -EBADF or -ENOTTY *)
    all: lazymatch goal with
         | EW : wr = true |- _ =>
             do 5 zstep; apply evt_done; cbv beta;
             lazymatch goal with |- implM _ ?c _ _ _ => let c' := eval cbv beta iota in c in change c with c' end;
             apply implM_bind_cps; apply implM_bind_cps; unfold g_sys_ioctlFW; apply implM_get_cps;
             replace (fd_rangeb fd) with true
               by (symmetry; unfold fd_rangeb; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia);
             apply implM_sys; step_ecall; split;
             [ at_node_red; split_spine; try reflexivity; try lia
             | intros rsp v Hdec; apply dec_isW_Some in Hdec as [-> ->]; apply evt_done; cbv beta;
               lazymatch goal with |- context [ioctl_resW ?s fd] =>
                 destruct (ioctl_resW_cases s fd) as [IR|IR]; rewrite IR end;
               lazymatch goal with |- implM _ (if ?c then _ else _) _ _ _ =>
                 replace c with false by (vm_compute; reflexivity) end;
               apply implM_ret; unfold eff0; sys_nret;
               zstep; first [if_true | if_false] ]
         | _ => idtac
         end.
    (* fn pointers close/read/write/seek; libc.threaded *)
    all: do 9 zstep.
    all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      destruct (thr_byte mm) as [tb TB];
      pose proof (u8ro_read usegs mm RTHREADED [tb] 0 tb (wz (symaddr (Symbols.Ubsan.s___libc + 0x1)%Z)) TB eq_refl ltac:(lia)
                    ltac:(unfold wa, RTHREADED; reflexivity)) as RDT end.
    all: zstep.
    all: do 4 zstep8.
    all: zstep. all: if_cases KT; zify_cond KT.
    all: (let symaddr_p2 := constr:(symaddr (Symbols.Ubsan.s_fdopen + 0x19c)%Z) in lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 symaddr_p2) _ _ _ _) => zstep; zstep | _ => idtac end).
    (* __ofl_add(f) *)
    all: do 2 zstep8.
    all: carve_frame 16%nat STS2.
    all: lazymatch goal with H : rw_cells _ _ (usp + -80) _ |- _ => rename H into FRO1 end.
    all: do 4 zstep8.
    (* __ofl_lock: __lock(&ofl_lock) with need_locks = 0 *)
    all: zstep8.
    all: carve_frame 16%nat STS2.
    all: lazymatch goal with H : rw_cells _ _ (usp + -96) _ |- _ => rename H into FRO2 end.
    all: do 6 zstep8.
    all: zstep8. all: do 2 zstep8. all: zstep8. all: first [if_true | if_false].
    all: zstep8.
    all: do 5 zstep8.
    (* head = 0: f->next = 0; head = f *)
    all: do 2 zstep8. all: zstep8. all: first [if_true | if_false].
    all: zstep8.
    (* __ofl_unlock: __unlock(&ofl_lock), lock word 0 *)
    all: zstep8. all: do 2 zstep8. all: zstep8. all: zstep8. all: zstep8. all: first [if_true | if_false].
    all: zstep8.
    all: do 5 zstep8.
    (* canary; epilogue *)
    all: do 3 zstep8. all: if_refl.
    all: do 7 zstep8.
    (* the frames back; the model answers Some f *)
    all: release_frame FRO2 STS2 (usp + -80).
    all: release_frame FRO1 STS2 (usp + -64).
    all: release_frame FRA STS2 (bv_unsigned sp).
    all: apply evt_done; cbv beta.
    all: lazymatch goal with |- implM _ ?c _ _ _ => let c' := eval cbv beta iota in c in change c with c' end.
    all: try apply implM_ret_cps.
    all: apply implM_ret.
    all: unfold fdopen_post; sys_finish.
    all: try (rewrite TP; exact ERRA).
    all: try (eapply rauxv_ok_frame; [exact AUXA | exact MUa | exact WMa |];
              apply Forall_cons; [cbn [fst snd]; unfold RAUXV_CELL; split; lia |];
              apply Forall_cons; [cbn [fst snd]; unfold RAUXV_CELL; split; lia |];
              apply Forall_cons; [cbn [fst snd]; unfold RAUXV_CELL; split; lia |]; apply Forall_nil).
    all: try (eapply rpres_but_frame; [exact RH | exact CEIL | exact GLO | exact MU | exact WM |];
              eapply rpres_but_munch; [exact PRESA | lia | exact MUa | exact WMa |];
              intros a Hc Ho; eapply fd_outside; [exact RHA | exact CEIL | exact GLO | exact RA64 | lia | exact Hc | exact Ho]).
    all: try reflexivity.
    all: try exact EFA. all: try exact ESO.
    all: try (eapply RHEAP_frame_proof; [exact RHA | exact MUa | exact WMa |];
              apply Forall_cons;
                [right; right; exists (bp, A, 1264); split; [left; reflexivity | cbn [blk_addr blk_size fst snd]; lia] |];
              apply Forall_cons; [left; cbn [fst snd]; lia |];
              apply Forall_cons; [right; left; unf_statics; cbn [fst snd]; lia |]; apply Forall_nil).
    all: try exact RBR.
    all: try (split; [exact OFLLA | exact OFLHA]).
    all: try ((do 2 eexists; split; [ | split; [exact FZ | exact TL]]); first [left; reflexivity | right; reflexivity]).
  Qed.

End FdopenProof.

Definition fdopen_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : GSt) (LB : list block) (lo B : Z) (errv : word)
         (fd : Z) (wr : bool) (Mo : Z) (mstr mslack : list byte),
    RHEAP (gs_p st) LB m -> rauxv_ok m B -> bv_unsigned sp <= B ->
    stk usegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo -> lo <= bv_unsigned sp - FDOPEN_STACK ->
    rw_cells usegs m (errno_addr tp) [C4 errv] -> tp = Z_to_bv 64 RATP -> mem_inv usegs m -> ssp_cells m rr_guard ->
    ro_bytes usegs Mo (mstr ++ b8 0 :: mslack) -> mode_ok wr mstr ->
    (- (Mo + Z.of_nat (length mstr) + 1)) mod 8 <= Z.of_nat (length mslack) ->
    1 <= Mo -> Mo + Z.of_nat (length mstr) + 1 + Z.of_nat (length mslack) <= lo ->
    ofl_cells m 0 -> 3 <= fd < 2 ^ 31 ->
    a0 = Z_to_bv 64 fd -> a1 = Z_to_bv 64 Mo ->
    implM usegs (mg_fdopen fd wr) st
      (fdopen_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc fd wr LB lo B m st)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (symaddr Symbols.Ubsan.s___fdopen)) fc None m (seg_rom usegs)).

Theorem fdopen_proof : fdopen_stmt.
Proof.
  unfold fdopen_stmt. intros until mslack.
  intros RH AUX SPB ST CEIL GLO LO ERR TP MI SSP MODE MODEOK PADM MO1 MO2 OFL FD -> ->.
  pose proof (bv_unsigned_in_range 64 sp) as SPHI. unfold bv_modulus in SPHI. cbn in SPHI.
  eapply fdopen_main; try eassumption; lia.
Qed.

End WithCeiling.
