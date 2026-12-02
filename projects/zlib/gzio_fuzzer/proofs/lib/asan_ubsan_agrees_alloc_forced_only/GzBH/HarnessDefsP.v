(* SPDX-License-Identifier: MIT *)
                                                  
(* reloc_lits: moved to the unpatched link (gzA2gzB-a2) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface R_glue_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzClose GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessB HarnessProP.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** The switch's 26 targets (case [cs] of [op % 26]): the table's words at 0x20f9c plus the table's address. *)
Definition JT_P : Z := 0x20f8c.
Definition jtP_list : list Z :=
  [551132; 551936; 551772; 551848; 551452; 552032; 552072; 551892; 552140; 551668; 552096; 551236; 551656;
   552060; 551224; 551836; 551176; 551988; 552084; 552192; 552020; 552044; 552184; 552248; 551764; 551720].
Definition jtP (cs : Z) : Z := nth (Z.to_nat cs) jtP_list 0.

Definition loopP_head : Z := 0x86884.   (* add s8, s9, 1: the next byte's address (UBSan-checked), then the
                                           shadow base from sp1 + 80 and the operation byte's shadow check *)
Definition loopP_join : Z := 0x874a8.   (* li s10, 0 *)
Definition loopP_exit : Z := 0x87640.   (* ld a0, 72(s1); gzclose *)

(** GzH/HarnessDefs' image-free definitions, restated here so that HWALK does not import the plain harness's
    files (their addresses are the plain image's): the operations still to run, the saved registers' order. *)
Definition ops_kP (k : nat) (d1 : list Z) : list gop :=
  match k with
  | O => match dec_op d1 with None => [] | Some (o, _) => [o] end
  | S _ => match dec_op d1 with
           | None => []
           | Some (o1, d2) => o1 :: match dec_op d2 with None => [] | Some (o2, _) => [o2] end
           end
  end.

Definition rsav_ofP (ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word) : list word :=
  [s11o; s10o; s9o; s8o; s7o; s6o; s5o; s4o; s3o; s2o; s1o; s0o; ra0].

(** What a handle owns (GzRel's [gz_allocs]: its state, its two buffers, its path, its message and its stream's
    blocks) is at most [5 + B] blocks for at most [B] stream blocks (the instance's for HarnessEpiP's [OWN26]). *)
Lemma owned_len : forall {ptr DS IS : Type} (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z))
    (B : nat) (f : option (gzst ptr DS IS)),
  (forall d, (length (dblocks d) <= B)%nat) -> (forall i, (length (iblocks i) <= B)%nat) ->
  (length (owned dblocks iblocks f) <= 5 + B)%nat.
Proof.
  intros ptr DS IS dblocks iblocks B [g|] HD HI; cbn [owned]; [| cbn [length]; lia].
  assert (BA : forall b : gzbuf ptr, (length (buf_allocs b) <= 1)%nat)
    by (intros b; unfold buf_allocs; destruct (b_ptr b); cbn [length]; lia).
  assert (ZA : (length (z_allocs dblocks iblocks g) <= B)%nat)
    by (unfold z_allocs; destruct (s_z (g_strm g)); first [apply HD | apply HI | cbn [length]; lia]).
  pose proof (BA (g_in g)) as B1. pose proof (BA (g_out g)) as B2.
  unfold gz_allocs, gz_owned.
  destruct (g_size g =? 0); destruct (g_msg g) as [[p bs]|];
    cbn [length app]; repeat rewrite length_app; cbn [length]; lia.
Qed.

Definition vb_okP (usp sp1 vb : Z) : Prop := vb mod 32 = 0 /\ usp - FUZZ_STACK_GZ <= vb <= sp1 - 96.

(** The mode cell's VLA shadow [vsh] in [hworldA]: 12 bytes, the first one poisoned (its left redzone, 0xca), so a
    case's __asan_allocas_unpoison, which drops the zero shadow bytes in front of the poisoned ones
    ([I_alloca.aunpois_vsh]), gives it back whole. *)
Definition vsh_okP (vsh : list byte) : Prop := length vsh = 12%nat /\ bv_unsigned (List.hd (Z_to_bv 8 0) vsh) <> 0.

Definition hcellsP (m : mem) (usp sp1 f file : Z) (live8 : bool) (rsav : list word) : Prop :=
  (exists j0 j16 j1 (w8 : word), rw_cells bsegs m sp1
     [CB 8 j0; C8 w8; CB 8 j16; C8 (wz (f + 128)); C8 (wz sp1); C8 (wz f); C8 (wz f); C8 (wz (f + 64));
      C8 (wz (f + 32)); C8 (wz file); C8 (wz 2147450880); CB 32 j1; C8 (wz f)]
     /\ (live8 = true -> w8 = wz (18446744073709551615 - (f + 64))))
  /\ (exists vb, rw_cells bsegs m (sp1 + 128) [C8 (wz vb)] /\ vb_okP usp sp1 vb)
  /\ (exists jb, rw_cells bsegs m (sp1 + 136) [CB (Z.to_nat (usp - 104 - (sp1 + 136))) jb])
  /\ rw_cells bsegs m (usp - 104) (map C8 rsav) /\ length rsav = 13%nat
  /\ rw_cells bsegs m f hw_hd
  /\ rw_cells bsegs m (f + 32) [CB 12 (gz_bytes (GZIO_NAME ++ [0]))]
  /\ rw_cells bsegs m (f ≫ 3 + 2147450880) hw_sh
  /\ (exists jv, rw_cells bsegs m (sp1 - 96) [CB 96 jv])
  /\ (exists jw, rw_cells bsegs m (f + 64) [CB 20 jw])
  /\ (exists je, rw_cells bsegs m (f + 128) [CB 4 je])
  /\ (exists ve, rw_cells bsegs m D_defs.ERRNO_A [C4 ve]).

Section Defs.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable hops : h_ops (@M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable cl_push : Cl -> Z * nat -> Cl.
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Variable hpot : option G -> Z.

(** [cl_push]'s laws (the instance: [cl_push c fk := mkGClA (clA_live c) (fk :: clA_frames c)]): the same
    chunks and one more frame; [env] at [c] gives it at [cl_push c fk] for a frame below [lo], apart from the owned
    blocks and above the image (RT_iface.af_frames_align; the instance's env keeps the lib's cells), and back; a frame of [cl_push c fk] is one of [c]; [c]'s own memory is [cl_push c fk]'s, and so is the
    pushed frame (below its last 8 bytes); a call's frame keeps the client's fake frames (below their last 8 bytes)
    and their shadow; last, musl's errno is every client's own memory (a CLIENT_STATIC row at the instance), so a
    call whose footprint does not name it keeps it. *)
Definition cl_push_laws : Prop :=
  (forall c fk, cl_live (cl_push c fk) = cl_live c)
  /\ (forall c fk, cl_frames (cl_push c fk) = fk :: cl_frames c)
  /\ (forall c fk s m O sp tp lo, env c s m O sp tp lo -> fst fk + fs_size (snd fk) <= lo ->
        Forall (fun iv => snd iv <= fst fk \/ fst fk + fs_size (snd fk) <= fst iv) (fp_of addr O) ->
        SEGTOP_A <= fst fk ->
        env (cl_push c fk) s m O sp tp lo)
  /\ (forall c fk s m O sp tp lo, env (cl_push c fk) s m O sp tp lo -> env c s m O sp tp lo)
  /\ (forall c fk s s' m m' sp X, frame (cl_push c fk) s s' m m' sp X -> frame c s s' m m' sp X)
  /\ (forall c fk s sp a n, client c s sp a n -> client (cl_push c fk) s sp a n)
  /\ (forall c f k s sp, client (cl_push c (f, k)) s sp f (fs_size k - 8))
  /\ (forall c s s' m m' sp X f k (x : word), frame c s s' m m' sp X -> In (f, k) (cl_frames c) -> 0 <= f ->
        (f <= bv_unsigned x < f + fs_size k - 8 \/ shad f <= bv_unsigned x < shad (f + fs_size k)) ->
        outside X (bv_unsigned x) -> m' x = m x)
  /\ (forall c s sp, client c s sp D_defs.ERRNO_A 4).

(** A call's client footprint [X] that holds none of [c]'s own memory (no byte of it is client memory at a state
    where [c]'s env held, at the frame's sp) can be dropped from [c]'s frame (plain GzH/HarnessCaseR's [L_fdrop] on
    the ASan image; the instance: keptA [c] lies in that client memory).  Case 17: gzerror writes errnum, in the
    harness's fake frame, which the driver's client does not own.  The bytes of [X] that [X'] names stay (mkstemp:
    the template drops, errno ([ERRNO_IV]) stays). *)
(** musl's errno lies in the image's statics, below the stack, every fake frame and its shadow. *)
Lemma errno_below : D_defs.ERRNO_A + 4 <= SEGTOP_A.
Proof. unfold D_defs.ERRNO_A, D_defs.TP_A, SEGTOP_A. lia. Qed.

Lemma errno_above : 0x10000 <= D_defs.ERRNO_A.
Proof. unfold D_defs.ERRNO_A, D_defs.TP_A. lia. Qed.

(** GzContractsB's [ERRNO_IV] is A/D_defs' errno cell. *)
Lemma errno_out : forall x, x < D_defs.ERRNO_A \/ D_defs.ERRNO_A + 4 <= x -> outside ERRNO_IV x.
Proof.
  intros x Hx. unfold ERRNO_IV, TP_A, D_defs.ERRNO_A, D_defs.TP_A in *. cbn [outside]. split; [lia | exact I].
Qed.

Definition law_fdropA : Prop :=
  forall c s s' m m' sp X X' (Σ0 : rts RT) s0 m0 O0 sp0 tp lo,
  frame c s s' m m' sp X -> env_A addr env cl_live cl_frames RT Σ0 c s0 m0 O0 sp0 tp lo ->
  (forall iv x, In iv X -> fst iv <= x < snd iv -> outside X' x ->
     x < USTACK_TOP /\ ~ aclient (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned sp) x) ->
  frame c s s' m m' sp X'.
Local Notation gzf := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).

(** GzH/HarnessDefs' rooms and epilogue, restated (see [ops_kP]): the handle's room below its position, the room
    at the loop's points and at an operation's start, and fuzz_one_p after its operations. *)
Definition gz_lowP (f : option G) (k : Z) : Prop :=
  forall g, f = Some g -> - POS_MAX + k <= Z.min 0 (x_pos (g_x g)).
Definition hroomP (k : nat) (r : option G) : Prop := gz_room r (Z.of_nat k * 2 ^ 61) /\ gz_lowP r (Z.of_nat k * 2 ^ 61).
Definition croomP (k : nat) (r : option G) : Prop :=
  gz_room r (Z.of_nat k * 2 ^ 61 + 2 ^ 32) /\ gz_lowP r (Z.of_nat k * 2 ^ 61 + 1) /\ (k <= 1)%nat.
Definition epikP (x : option G * bool) : @M St Z :=
  let (file', stop) := x in
  gbind gops (gzclose gops gfuel file')
    (fun _ => gbind gops (remove_path gops hops GZIO_NAME)
                (fun _ => gbind gops (h_vla_close hops) (fun _ => gret gops (if stop then -1 else 0)))).

(** The live chunks a run may have added after gzopen and [i] operations, at GzFkA's flat lv (gzopen 2, any
    operation at most 24): HWALK's composition through the calls' flat posts. *)
Definition live_used (i : nat) : nat := 2 + 24 * i.

Definition hworldA (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (tp : word)
    (rsav : list word) (sp1 f : Z) (vsh : list byte)
    (s : St) (m : mem) (Σ : rts RT) (r : option G) (file dp : Z) (rest : list Z) : Prop :=
  envA Σ0 c s0st m00 [] (wz usp) tp lo /\ ART RT Σ0 m00 /\ frame c s0st s m00 m (wz usp) ERRNO_IV
  /\ envA Σ (cl_push c (f, 2%nat)) s m (owned r) (wz (sp1 - 96)) tp lo /\ gzf s m file r /\ mode_ok r /\ api_ok r
  /\ hcellsP m usp sp1 f file ((0 <? zlen rest) || (0 <? Z.of_nat i)) rsav
  /\ bytes_at bsegs m dp (gz_bytes rest) /\ Forall (fun x => 0 <= x < 256) rest
  /\ (0 < zlen rest -> acc bsegs m dp (zlen rest))
  /\ client (cl_push c (f, 2%nat)) s (wz (sp1 - 96)) dp (zlen rest) /\ 0 < dp /\ dp + zlen rest <= lo
  /\ zlen rest < 2 ^ 31
  /\ (sp1 = usp - 256 \/ sp1 = usp - 272) /\ sp1 mod 32 = 0 /\ usp mod 16 = 0
  /\ lo + FUZZ_STACK_GZ <= usp /\ usp + 16 <= USTACK_TOP
  /\ 0 < f /\ f mod 64 = 0 /\ f + 256 <= rt_sp0 RT Σ0 - STACK_WIN /\ (f + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= f)
  /\ ART RT Σ m /\ mem_inv bsegs m /\ stk bsegs m lo (sp1 - 96)
  /\ rt_frames RT Σ = (f, 2%nat) :: rt_frames RT Σ0 /\ rt_sp0 RT Σ = rt_sp0 RT Σ0
  /\ (length fs <= 1 + i)%nat
  /\ rt_credit RT Σ0 - rt_credit RT Σ + hpot r <= HARNESS_FRAME_CR + fold_right Z.add 0 (map cr_of fs)
  /\ (length (rt_live RT Σ) <= length (rt_live RT Σ0) + live_used i)%nat
  /\ rt_sp0 RT Σ0 - STACK_WIN <= lo
  /\ (length (rt_frames RT Σ0) + FUZZ_FK_GZ <= FRAMES_MAX)%nat
  /\ FUZZ_CR_GZ <= rt_credit RT Σ0
  /\ Z.of_nat (length (rt_live RT Σ0)) + FUZZ_LIVE_GZ <= LIVE_MAX
  /\ (0 < zlen rest -> exists p n, In (p, n) (cl_live c) /\ p <= dp /\ dp + zlen rest <= p + n)
  (* the fake frame and its shadow were no client memory at the entry (the prologue: B/Zh_kit.newframe_apart), so
     the harness's own stores there keep env and the frame since the entry (law_A_keep at Σ0; case 17, the
     epilogue), and [law_fdropA] drops a callee footprint there (gzerror's errnum) *)
  /\ (forall x, f <= x < f + 256 \/ f ≫ 3 + 2147450880 <= x < f ≫ 3 + 2147450880 + 32 ->
        ~ aclient (rt_live RT Σ0) (rt_frames RT Σ0) (sp1 - 96) x)
  (* W2 (RT_ART=1): the mode cell's VLA put 12 shadow bytes on the stack shadow, over zeros down from the entry's
     ceiling to sp1 (__asan_alloca_poison's apois_vsh), so the ceiling is sp1 - 96 ([hw_ceil]); every call keeps
     rt_vsh (kit (e2)), and the epilogue's two unpoison calls give the entry's back *)
  /\ rt_vsh RT Σ = vsh ++ zrun ((rt_ceil RT Σ0 - sp1) / 8) ++ rt_vsh RT Σ0 /\ vsh_okP vsh
  /\ usp <= rt_ceil RT Σ0
  /\ sz_ok r.

(** W2: the ceiling at the loop's points, from hworldA's last two conjuncts: the mode cell's 12 shadow bytes over the
    zeros down to sp1 put it at sp1 - 96, the VLA's base (a gz call from there passes kit (e2)'s ceiling premise). *)
Lemma hw_ceil : forall (Σ0 Σ : rts RT) (sp1 : Z) (vsh : list byte),
  rt_vsh RT Σ = vsh ++ zrun ((rt_ceil RT Σ0 - sp1) / 8) ++ rt_vsh RT Σ0 -> vsh_okP vsh ->
  sp1 <= rt_ceil RT Σ0 -> sp1 mod 8 = 0 -> rt_ceil RT Σ = sp1 - 96.
Proof.
  intros Σ0 Σ sp1 vsh E (L & _) S M. unfold rt_ceil in *. rewrite E, !length_app, L. unfold zrun. rewrite repeat_length.
  rewrite !Nat2Z.inj_add, Z2Nat.id by (apply Z.div_pos; lia).
  set (n0 := Z.of_nat (length (rt_vsh RT Σ0))) in *.
  Z.div_mod_to_equations. lia.
Qed.

(** Where an operation of iteration [k] leaves the machine: at the join with the loop's registers and the input
    [rest'] still to decode at [dp'], or, for an operation that ends the call, at the exit with -1 in s10 (the
    both image's result register).  [x] is run_op_p's result: the handle and the stop flag; [fs'] the gz functions
    called so far, this operation's included.  The registers at the join, on the both image (the loop [0x86884,
    0x87640) writes none of s0, s1, s2, s7, and s4 only at the join): s0 the old sp, s1 the frame, s2 the fake
    frame's shadow address, s3 the input left, s4 the counter, s7 the jump table, s8 the input's next byte; the
    handle is in the frame's cell at sp1 + 72 and the shadow base in the cell at sp1 + 80 ([hcellsP]).  At the exit
    only s0, s1, s2 and s10 matter (the epilogue reads the handle, the name and f from the frame and uses s2). *)
Definition at_joinA (k : nat) (fs' : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT)
    (lo usp : Z) (gp tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte)
    (dp' : Z) (rest' : list Z) (x : option G * bool) (s' : St) (cf : config) : Prop :=
  exists (file' : Z) (Σ' : rts RT)
         (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m' : mem),
    hworldA (2 - k) fs' c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s' m' Σ' (fst x) file' dp' rest' /\ frm0 fc
    /\ hroomP k (fst x)
    /\ ASTA RT Σ' (fun _ => True)
         (eq (if snd x
              then MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                           s3v (wz (f ≫ 3 + 2147450880)) s4v s5v s6v s7v s8v s9v (wz (-1)) s11v t3 t4 t5 t6)
                      F (wz loopP_exit) fc None m' (seg_rom bsegs)
              else MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                           (wz (zlen rest')) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) s5v s6v (wz JT_P)
                           (wz dp') s9v s10v s11v t3 t4 t5 t6)
                      F (wz loopP_join) fc None m' (seg_rom bsegs))) cf.

(** The gz functions each case of the switch calls (at most one; the version / flags / table / error-code cases
    call none of the gz layer). *)
Definition calls_of (cs : Z) : list gz_fn :=
  match cs with
  | 0 => [FGzputc] | 1 => [FGzputs] | 2 => [FGzfwrite] | 3 => [FGzread] | 4 => [FGzseek] | 5 => [FGztell]
  | 6 => [FGzgetc] | 7 => [FGzungetc] | 8 => [FGzgets] | 9 => [FGzsetparams] | 10 => [FGzflush]
  | 11 => [FGzprintf] | 12 => [FGzoffset] | 13 => [FGzrewind] | 14 => [FGzeof] | 15 => [FGzdirect]
  | 16 => [FGzbuffer] | 17 => [FGzerror] | 18 => [FGzclearerr] | 19 => [FGzfread] | 20 => [FGzgetc_]
  | 21 => [FGzclose] | _ => []
  end.

(** Case [cs] of the switch, from its target with the operation's byte [b] (b mod 26 = cs) consumed, to the
    join or the exit: an implMA of run_op_p on the decoded operation.  The registers are the dispatch's, on the
    both image: s0 the old sp, s1 the frame, s2 the fake frame's shadow address, s3 the input left after the byte,
    s4 the counter, s5 the input left with it, s7 the jump table, s8 the next byte, s9 the operation byte, and a3
    the shadow base (the loop head reloads it from sp1 + 80 and the cases' shadow checks use it); the handle is in
    the frame's cell at sp1 + 72.  The call starts at a config whose machine state is that one, at [Σ]. *)
Definition case_stmtA (cs : Z) : Prop :=
  forall (k : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (gp tp : word)
    (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp b : Z) (d' : list Z)
    (ra t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  (k <= 1)%nat -> b mod 26 = cs ->
  hworldA (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (b :: d') -> frm0 fc ->
  croomP k r -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc
    (eq (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 (wz 2147450880) a4 a5 a6 a7
                 (wz (zlen d')) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) (wz (zlen (b :: d'))) s6v
                 (wz JT_P) (wz (dp + 1)) (wz dp) s10v s11v t3 t4 t5 t6)
            F (wz (jtP cs)) fc None m (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF (run_op_p gops hops gfuel r (fst (dec_op_body cs d'))) s
    (at_joinA k (fs ++ calls_of cs) c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh
       (dp + zlen (b :: d') - zlen (snd (dec_op_body cs d'))) (snd (dec_op_body cs d')))
    cf.

(** FUZZ_GZ's post (GzAH/HarnessB [fuzz_gz]) at the entry's registers, world and runtime state [Σ0]. *)
Definition hpostA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z)
    (Σ0 : rts RT) : Z -> St -> config -> Prop :=
  fun r s' cf' => exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
      (fun ms' => gz_post bsegs (envA Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    c s m lo ERRNO_IV [] (fun _ => [])
                    (fun r0 _ m' a0' => a0' = gzw r0 /\ exists v, rw_cells bsegs m' D_defs.ERRNO_A [C4 v]) r s' ms'
                  /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ0 /\ rt_credit RT Σ0 - FUZZ_CR_GZ <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ0 /\ rt_vsh RT Σ' = rt_vsh RT Σ0
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ0))%nat.

(** The epilogue, from the loop's exit with the result in s10 (0, or -1 for an operation that ended the call) and
    the fake frame's shadow address in s2: gzclose of the handle read from sp1 + 72, remove, the mode cell's end,
    the fake frame's release, the return. *)
Definition epi_stmtA : Prop :=
  forall (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (gp tp : word)
    (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (fx : option G) (file dp : Z) (rest : list Z)
    (stop : bool) (ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s4v s5v s6v s7v s8v s9v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (PMc : Model -> Prop) (cf : config),
  hworldA i fs c s0st m00 Σ0 lo usp tp (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o) sp1 f vsh
    s m Σ fx file dp rest ->
  frm0 fc -> gz_room fx 0 -> (i <= 2)%nat -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc
    (eq (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                 s3v (wz (f ≫ 3 + 2147450880)) s4v s5v s6v s7v s8v s9v (wz (if stop then -1 else 0)) s11v
                 t3 t4 t5 t6)
            F (wz loopP_exit) fc None m (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF (epikP (fx, stop)) s
    (hpostA ra0 (wz usp) gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo Σ0) cf.

End Defs.
