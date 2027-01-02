(* SPDX-License-Identifier: MIT *)
(** * GzAH.HarnessDefsP — what HWALK's loop proofs share on gzio_fuzzer's PATCHED ASan harness (the interfaces, in projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessDefs's shape)

    LLVMFuzzerTestOneInput's operation loop on the patched ASan build: the switch's targets ([jtP], from the table
    at 0x20f9c), the loop's points, the operations still to run ([ops_kP]), the harness's own memory at the loop's
    points ([hcellsP]), the world there ([hworldA]), and the statements the loop files prove: each case of the
    switch from its target to the join or the exit ([case_stmtA]), and the epilogue from the exit ([epi_stmtA]).

    Beside plain's hworld, the ASan world carries the runtime: [ART] at the current state [Σ], the harness's fake
    frame [f] pushed on the entry's frames, the input addressable (each byte's shadow is checked inline), the credit
    spent by the calls so far ([fs]: their functions) and the live chunks they may have added (kit (d)'s flat lv;
    kit (e) will bound the live SET).
    - [vsh], the mode cell's VLA shadow: with the ART stage (RT_ART=1), [hworldA] gains [rt_vsh Σ = vsh ++ rt_vsh Σ0]
      and [rt_ceil Σ = sp1 - 96] (the VLA poisoned below the old ceiling).  The parameter is in every statement
      now, so that edit changes no signature.
    - Harness patch 05 (the mkstemp result): the loop keeps the handle in s10 (no longer the frame's
      cell at sp1 + 80) and the shadow base in s11 (was s10); the name [f + 32] leaves the registers (was s11; the
      frame's cell at sp1 + 48 now) and s2 holds the constant 79, /26's multiplier (was the fake frame's shadow, now
      the cell at sp1 + 72).  So [hcellsP] no longer names the handle, and the loop's register files carry it.
    - This build: /26's multiplier is an immediate (`li a1,79`), s2 holds the
      input left (was s3), s3 the fake frame's shadow [f ≫ 3 + 2147450880] (was the cell at sp1 + 72), the shadow
      base is the cell at sp1 + 72 (was sp1 + 80), and the calls spill the handle at sp1 + 80 (was sp1 + 24). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Shadow RT_iface R_glue_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzClose GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import ImplMA GzContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAW Require Import GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAH Require Import HarnessA HarnessProP.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** The switch's 26 targets (case [cs] of [op % 26]): the table's words at 0x20f9c plus the table's address. *)
Definition JT_P : Z := 0x20f84.
Definition jtP_list : list Z :=
  [550516; 551212; 551064; 551136; 550812; 551300; 551340; 551176; 551400; 550976; 551364; 550604; 550964;
   551328; 550592; 551124; 550552; 551256; 551352; 551448; 551288; 551312; 551440; 551500; 551056; 551020].
Definition jtP (cs : Z) : Z := nth (Z.to_nat cs) jtP_list 0.

Definition loopP_head : Z := 0x86628.   (* srl a0, s8, 3: the operation byte's shadow check *)
Definition loopP_join : Z := 0x86ef4.   (* li s9, 0 *)
Definition loopP_exit : Z := 0x8731c.   (* mv a0, s10; gzclose *)

(** projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessDefs's image-free definitions, restated here so that HWALK does not import the plain harness's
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

Definition hcellsP (m : mem) (usp sp1 f : Z) (rsav : list word) : Prop :=
  (exists j0 j1 j2, rw_cells asegs m sp1
     [CB 32 j0; C8 (wz (f + 64)); C8 (wz sp1); C8 (wz (f + 32)); C8 (wz f); C8 (wz f); C8 (wz 2147450880);
      CB 8 j2; CB 32 j1; C8 (wz f)])
  /\ (exists vb, rw_cells asegs m (sp1 + 128) [C8 (wz vb)] /\ vb_okP usp sp1 vb)
  /\ (exists jb, rw_cells asegs m (sp1 + 136) [CB (Z.to_nat (usp - 104 - (sp1 + 136))) jb])
  /\ rw_cells asegs m (usp - 104) (map C8 rsav) /\ length rsav = 13%nat
  /\ rw_cells asegs m f hw_hd
  /\ rw_cells asegs m (f + 32) [CB 12 (gz_bytes (GZIO_NAME ++ [0]))]
  /\ rw_cells asegs m (f ≫ 3 + 2147450880) hw_sh
  /\ (exists jv, rw_cells asegs m (sp1 - 96) [CB 96 jv])
  /\ (exists je, rw_cells asegs m (f + 64) [CB 4 je])
  /\ (exists ve, rw_cells asegs m D_defs.ERRNO_A [C4 ve]).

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
    where [c]'s env held, at the frame's sp) can be dropped from [c]'s frame (plain [L_fdrop] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessCaseR.v on
    the ASan image; the instance: keptA [c] lies in that client memory).  Case 17: gzerror writes errnum, in the
    harness's fake frame, which the driver's client does not own.  The bytes of [X] that [X'] names stay (mkstemp:
    the template drops, errno ([ERRNO_IV]) stays). *)
(** musl's errno lies in the image's statics, below the stack, every fake frame and its shadow. *)
Lemma errno_below : D_defs.ERRNO_A + 4 <= SEGTOP_A.
Proof. unfold D_defs.ERRNO_A, D_defs.TP_A, SEGTOP_A. lia. Qed.

Lemma errno_above : 0x10000 <= D_defs.ERRNO_A.
Proof. unfold D_defs.ERRNO_A, D_defs.TP_A. lia. Qed.

(** GzContractsA's [ERRNO_IV] is A/D_defs' errno cell. *)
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
Local Notation gzf := (gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).

(** projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessDefs's rooms and epilogue, restated (see [ops_kP]): the handle's room below its position, the room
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
  /\ envA Σ (cl_push c (f, 1%nat)) s m (owned r) (wz (sp1 - 96)) tp lo /\ gzf s m file r /\ mode_ok r /\ api_ok r
  /\ hcellsP m usp sp1 f rsav
  /\ bytes_at asegs m dp (gz_bytes rest) /\ Forall (fun x => 0 <= x < 256) rest
  /\ (0 < zlen rest -> acc asegs m dp (zlen rest))
  /\ client (cl_push c (f, 1%nat)) s (wz (sp1 - 96)) dp (zlen rest) /\ 0 < dp /\ dp + zlen rest <= lo
  /\ zlen rest < 2 ^ 31
  /\ (sp1 = usp - 256 \/ sp1 = usp - 272) /\ sp1 mod 32 = 0 /\ usp mod 16 = 0
  /\ lo + FUZZ_STACK_GZ <= usp /\ usp + 16 <= USTACK_TOP
  /\ 0 < f /\ f mod 64 = 0 /\ f + 128 <= rt_sp0 RT Σ0 - STACK_WIN /\ (f + 128 <= 0x7fff7000 \/ 0x10007fff8000 <= f)
  /\ ART RT Σ m /\ mem_inv asegs m /\ stk asegs m lo (sp1 - 96)
  /\ rt_frames RT Σ = (f, 1%nat) :: rt_frames RT Σ0 /\ rt_sp0 RT Σ = rt_sp0 RT Σ0
  /\ (length fs <= 1 + i)%nat
  /\ rt_credit RT Σ0 - rt_credit RT Σ + hpot r <= HARNESS_FRAME_CR + fold_right Z.add 0 (map cr_of fs)
  /\ (length (rt_live RT Σ) <= length (rt_live RT Σ0) + live_used i)%nat
  /\ rt_sp0 RT Σ0 - STACK_WIN <= lo
  /\ (length (rt_frames RT Σ0) + FUZZ_FK_GZ <= FRAMES_MAX)%nat
  /\ FUZZ_CR_GZ <= rt_credit RT Σ0
  /\ Z.of_nat (length (rt_live RT Σ0)) + FUZZ_LIVE_GZ <= LIVE_MAX
  /\ (0 < zlen rest -> exists p n, In (p, n) (cl_live c) /\ p <= dp /\ dp + zlen rest <= p + n)
  (* the fake frame and its shadow were no client memory at the entry (the prologue: A/Zh_kit.newframe_apart), so
     the harness's own stores there keep env and the frame since the entry (law_A_keep at Σ0; case 17, the
     epilogue), and [law_fdropA] drops a callee footprint there (gzerror's errnum) *)
  /\ (forall x, f <= x < f + 128 \/ f ≫ 3 + 2147450880 <= x < f ≫ 3 + 2147450880 + 16 ->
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
    [rest'] still to decode at [dp'], or, for an operation that ends the call, at the exit with -1 in s9.  [x] is
    run_op_p's result: the handle and the stop flag; [fs'] the gz functions called so far, this operation's
    included.  The registers at the join (g14a build): s0 the old sp, s1 the frame, s2 the input left, s3 the fake
    frame's shadow, s4 the counter, s6 the jump table, s7 the input's next byte, s10 the handle, s11 the shadow base;
    at the exit only s0, s1, s3 (the epilogue's shadow stores), s9, s10 and s11 matter (the epilogue reloads s2 and
    s7 from the frame). *)
Definition at_joinA (k : nat) (fs' : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT)
    (lo usp : Z) (gp tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte)
    (dp' : Z) (rest' : list Z) (x : option G * bool) (s' : St) (cf : config) : Prop :=
  exists (file' : Z) (Σ' : rts RT)
         (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m' : mem),
    hworldA (2 - k) fs' c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s' m' Σ' (fst x) file' dp' rest' /\ frm0 fc
    /\ hroomP k (fst x)
    /\ ASTA RT Σ' (fun _ => True)
         (eq (if snd x
              then MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                           s2v (wz (f ≫ 3 + 2147450880)) s4v s5v s6v s7v s8v (wz (-1)) (wz file') (wz 2147450880)
                           t3 t4 t5 t6)
                      F (wz loopP_exit) fc None m' (seg_rom asegs)
              else MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                           (wz (zlen rest')) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) s5v (wz JT_P) (wz dp') s8v
                           s9v (wz file') (wz 2147450880) t3 t4 t5 t6)
                      F (wz loopP_join) fc None m' (seg_rom asegs))) cf.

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
    join or the exit: an implMA of run_op_p on the decoded operation.  The registers are the dispatch's: s0 the
    old sp, s1 the frame, s2 the input left after the byte, s3 the fake frame's shadow (g14a build), s4 the counter,
    s5 the input left with it, s6 the jump table, s7 the next byte, s8 the operation byte, s10 the handle, s11 the shadow base; the
    call starts at a config whose machine state is that one, at [Σ]. *)
Definition case_stmtA (cs : Z) : Prop :=
  forall (k : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (gp tp : word)
    (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp b : Z) (d' : list Z)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  (k <= 1)%nat -> b mod 26 = cs ->
  hworldA (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (b :: d') -> frm0 fc ->
  croomP k r -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc
    (eq (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                 (wz (zlen d')) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) (wz (zlen (b :: d'))) (wz JT_P)
                 (wz (dp + 1)) (wz dp) s9v (wz file) (wz 2147450880) t3 t4 t5 t6)
            F (wz (jtP cs)) fc None m (seg_rom asegs))) cf ->
  implMA asegs node nstep obsF (run_op_p gops hops gfuel r (fst (dec_op_body cs d'))) s
    (at_joinA k (fs ++ calls_of cs) c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh
       (dp + zlen (b :: d') - zlen (snd (dec_op_body cs d'))) (snd (dec_op_body cs d')))
    cf.

(** FUZZ_GZ's post (GzAH/HarnessA [fuzz_gz]) at the entry's registers, world and runtime state [Σ0]. *)
Definition hpostA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z)
    (Σ0 : rts RT) : Z -> St -> config -> Prop :=
  fun r s' cf' => exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
      (fun ms' => gz_post asegs (envA Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    c s m lo ERRNO_IV [] (fun _ => [])
                    (fun r0 _ m' a0' => a0' = gzw r0 /\ exists v, rw_cells asegs m' D_defs.ERRNO_A [C4 v]) r s' ms'
                  /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ0 /\ rt_credit RT Σ0 - FUZZ_CR_GZ <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ0 /\ rt_vsh RT Σ' = rt_vsh RT Σ0
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ0))%nat.

(** The epilogue, from the loop's exit with the result in s9 (0, or -1 for an operation that ended the call):
    gzclose, remove, the mode cell's end, the fake frame's release, the return. *)
Definition epi_stmtA : Prop :=
  forall (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (gp tp : word)
    (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (fx : option G) (file dp : Z) (rest : list Z)
    (stop : bool) (ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (PMc : Model -> Prop) (cf : config),
  hworldA i fs c s0st m00 Σ0 lo usp tp (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o) sp1 f vsh
    s m Σ fx file dp rest ->
  frm0 fc -> gz_room fx 0 -> (i <= 2)%nat -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc
    (eq (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                 s2v (wz (f ≫ 3 + 2147450880)) s4v s5v s6v s7v s8v (wz (if stop then -1 else 0)) (wz file)
                 (wz 2147450880) t3 t4 t5 t6)
            F (wz loopP_exit) fc None m (seg_rom asegs))) cf ->
  implMA asegs node nstep obsF (epikP (fx, stop)) s
    (hpostA ra0 (wz usp) gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo Σ0) cf.

End Defs.
