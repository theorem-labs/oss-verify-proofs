(* SPDX-License-Identifier: MIT *)
(** * GzA.PGzungetcOkA — gzungetc's contract on gzio's ASan image

    [gzungetc_okA : GzReadContractsA.gzungetc_stmtA], GzRU.PUngetc's proof on PGzungetcA's walks:
    - NULL and a handle that is not a read handle: -1;
    - a fresh read handle (x.have = 0): gz_look first, by [gz_look_stmtA] (its result is not used);
    - the error test ([uA_j1]); a pending skip: gz_skip's loop ([uA_loop]);
    - c < 0 ([uA_kexit]); the push ([uA_push]: the byte at the end of out, before x.next, or no room: gz_error by
      [gz_error_stmtA], then the return by [uA_exit_b]).
    zlib 1.4: the
    inlined gz_skip calls gz_fetch at most ONCE on the empty file, by [PGzfetchA.gz_fetch_stmtAE] (the full budget;
    its 0 comes with eof set, so the next turn is the end-of-input arm, which may call gz_error).  The budget: gz_look's,
    gz_fetch's and gz_error's credits and live chunks within gzungetc's (it takes no fake frame of its own; [Hres]). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Exec ITree Nodes
  RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzR Require Import GzReadContracts GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzRU Require Import UngModel UngErr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import ImplMA GzContractsA GzReadContractsA GzLibContractsA GzKeepA
  WalkA KitA GzReadKitA GzSkipKitA PGzungetcA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import GzErrno14A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require PGzfetchA PGzlookA PGzavailA PGzdecompA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzR Require RLook PDecomp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAW Require Import GzPotA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

(** A read handle back as a read handle: its potential does not grow (GzPotA's [pot_keep]). *)
Lemma uA_pot_rd : forall {ptr DS IS : Type} (g g' : gzst ptr DS IS), g_mode g = GZ_READ -> g_mode g' = GZ_READ ->
  pot_keep (Some g) (Some g').
Proof.
  intros ptr DS IS g g' Hm Hm' ga gb E1 E2. injection E1 as <-. injection E2 as <-.
  split; [congruence|]. intros Hw. rewrite Hm in Hw. unfold GZ_READ, GZ_WRITE in Hw. lia.
Qed.

(** Any handle's model head as [gunA_hd], its junk word whatever the four bytes at 68 hold (a write handle's junk is
    free in [pad0_14]; PGzlookA's [glk_hd_ofA] without the mode premise, for gzungetc's "not a read handle" walk). *)
Lemma uA_hd_any : forall {ptr DS IS : Type} (g : gzst ptr DS IS) m A have nxt pos mode fd path size want inp outp
                         direct how start eof past level strategy reset skip seek err msg p pad1,
  rw_cells asegs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                        reset skip seek err msg (pad0_14 g p) pad1) ->
  exists jk, rw_cells asegs m A
               (gunA_hd have nxt pos mode fd path size want inp outp direct jk how (g_again g) start eof past level
                        strategy reset skip err msg (firstn 4 p) (firstn 4 (skipn 12 p)) pad1).
Proof.
  intros ptr DS IS g m A have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset
         skip seek err msg p pad1 H.
  assert (L : (16 <= length p)%nat) by (eapply GzHead14.head_cells_pad0_len; exact H).
  destruct (RLook.glk_runs_len p L) as (L1 & L2 & L3 & L4).
  pose proof H as [[W _] _].
  rewrite (RLook.glk_pad0_split g p L) in H, W.
  destruct (RLook.glk_pad0_4444 g _ _ _ _ L1 L2 L3 L4) as (E1 & E2 & E3 & E4).
  assert (Ej : exists jk, (if g_mode g =? GZ_READ then le4 (wz (g_junk g)) else firstn 4 (skipn 4 p)) = le4 (wz jk)).
  { destruct (g_mode g =? GZ_READ); [exists (g_junk g); reflexivity|].
    destruct (le4_of_bytes _ L2) as (z & _ & Ez). exists z. symmetry. exact Ez. }
  destruct Ej as (jk & Ej). rewrite Ej in E2. exists jk.
  unfold gz_head in H, W. rewrite E1, E2, E3, E4 in H, W.
  eapply PGzlookA.glk_recast; [exact H| |].
  - unfold gunA_hd. cbn [cells_wf cell_wf] in W |- *. tauto.
  - unfold gunA_hd. cbn [cells_bytes cbytes]. reflexivity.
Qed.

Section Main.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variables (pc_of stack_of : gz_fn -> Z).
Hypothesis Hpc : pc_of FGzungetc = GUNA.
Hypothesis Hpcl : pc_of FGz_look = GUNA_LOOK.
Hypothesis Hpcf : pc_of FGz_fetch = GUNA_FETCH.
Hypothesis Hpce : pc_of FGz_error = GUNA_ERR.
(* gzungetc's frame is 192 (add sp,sp,-192 at 0xa3a20).  Its callees are
   1.3.1's (gz_look, gz_fetch, gz_error); gz_error now has three sites: the stall arm (0xa3b58, unreachable: gz_er's
   again = 0), the inlined gz_skip's end-of-input arm (0xa3d50) and the full push (0xa3df4), and at most one of the
   last two runs (after the end-of-input arm x.have = 0, so the push is not full), as Hres says. *)
Hypothesis Hstk : 192 + RT_STACK <= stack_of FGzungetc /\ 192 + stack_of FGz_look <= stack_of FGzungetc
                  /\ 192 + stack_of FGz_fetch <= stack_of FGzungetc /\ 192 + stack_of FGz_error <= stack_of FGzungetc.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable rd_eof : St -> Z -> Prop.
Hypothesis Hlaws : env_laws asegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law asegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law asegs addr zri iblocks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Hypothesis Hres : (fk_of FGz_look <= fk_of FGzungetc)%nat /\ (fk_of FGz_fetch <= fk_of FGzungetc)%nat
                  /\ (fk_of FGz_error <= fk_of FGzungetc)%nat
                  /\ 0 <= cr_of FGz_look /\ 0 <= cr_of FGz_fetch /\ 0 <= cr_of FGz_error
                  /\ cr_of FGz_look + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGzungetc
                  /\ (lv_of FGz_look + lv_of FGz_fetch + lv_of FGz_error <= lv_of FGzungetc)%nat.
(** The instance laws, as in PGzlookOkA. *)
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).
Hypothesis Hheap : law_heap_below addr env.
Hypothesis law_errno_cellA : errno_cell_lawA addr env.
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_eof s fd -> rd_eof s' fd.
(** The callees. *)
Hypothesis LOOKA :
  gz_look_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live
    cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Hypothesis FETCHAE :
  PGzfetchA.gz_fetch_stmtAE gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    cl_live cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Hypothesis ERRA : gz_error_stmtA gops pc_of stack_of addr env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
(** A stream's blocks: at most 5 (DRV's IB_LEN; the instance's inflate state is one block), so gz_error's other
    blocks (in, out, the path and the stream's) are at most 9, as its statement asks. *)
Hypothesis Hiblen : forall i, (length (iblocks i) <= 5)%nat.

(** The no-room message (0x23e00, "out of room to push characters") is a literal the runtime keeps addressable:
    its ACC_LITS row. *)
Lemma uA_lit : ro_litA RT GUNA_MSG (zlen msg_no_room + 1).
Proof.
  assert (E : zlen msg_no_room + 1 = 31) by reflexivity. rewrite E.
  unfold ro_litA, GUNA_MSG. split; [lia|]. split; [unfold SEGTOP_A; lia|].
  intros Σ0 m0 HA0. pose proof (af_acc_lits RT AF Σ0 m0 HA0) as H. rewrite Forall_forall in H.
  apply (H (0x23e00, 31)). unfold ACC_LITS. repeat (first [left; reflexivity | right]).
Qed.

(** The message and the rodata after its NUL up to the next 8-aligned address (one 0 byte: strlen reads words). *)
Lemma uA_msg_ro : ro_bytes asegs GUNA_MSG (gz_bytes (msg_no_room ++ [0])).
Proof. unfold GUNA_MSG. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma uA_msg_slack : ro_bytes asegs (GUNA_MSG + zlen msg_no_room + 1) (gz_bytes [0]).
Proof. unfold GUNA_MSG. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma uA_msg_cstr : forall m, mem_inv asegs m -> GzContracts.cstr asegs m GUNA_MSG msg_no_room.
Proof.
  intros m Hmi. split.
  - unfold GUNA_MSG. apply ro_bytes_at; [exact Hmi| lia| cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity.
  - unfold msg_no_room. repeat (apply Forall_cons; [lia|]). apply Forall_nil.
Qed.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzh := (gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation rapi := (res_api asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation implMA := (implMA asegs node nstep obsF).

Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g0 : G).
Variables (ch : Z) (Σ : rts RT).
Local Notation A := (addr (g_self g0)).
Local Notation usp := (bv_unsigned sp).
Hypothesis HenvE : envA Σ c sE mE (owned (Some g0)) sp tp lo.
Hypothesis HartE : ART RT Σ mE.
Hypothesis HcallE : call_ok RT Σ mE sp lo.
Hypothesis HceilE : usp <= rt_ceil RT Σ.
Hypothesis HlenE : lo <= usp - stack_of FGzungetc.
Hypothesis HfkE : (length (rt_frames RT Σ) + fk_of FGzungetc <= FRAMES_MAX)%nat.
Hypothesis HcrE : cr_of FGzungetc <= rt_credit RT Σ.
Hypothesis HlvE : Z.of_nat (length (rt_live RT Σ)) + Z.of_nat (lv_of FGzungetc) <= LIVE_MAX.
Hypothesis Hch : in_int ch.
Hypothesis HU : gz_used g0 <= POS_MAX.
Hypothesis Hm0 : g_mode g0 = GZ_READ.
Hypothesis HA0 : 0 < A.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.

(** gzungetc's contract's post at this call. *)
Definition uA_Q (r : option G * Z) (s' : St) (cf' : config) : Prop :=
  exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
      (fun ms' => gz_post asegs (envA Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    c sE mE lo ERRNO_IV [] (fun r => owned (fst r))
                    (fun r s' m' a0' => rapi (Some g0) 0 A r s' m' a0' /\ rd_ok rd_eof (fst r) s'
                                        /\ pot_keep (Some g0) (fst r) /\ errno_cellA m') r s' ms'
                  /\ rt_after_f RT Σ' usp lo mE (ms_mem ms')) cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr_of FGzungetc <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGzungetc)%nat
    /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g0)) (owned (fst r)).

Lemma uA_facts : 0x7fff7f800000 <= lo /\ lo <= usp - 192 /\ usp + 16 <= USTACK_TOP /\ usp mod 16 = 0
                 /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo + RT_STACK <= usp - 192 /\ A + 248 < 2 ^ 47.
Proof.
  pose proof HcallE as (_ & LOW & _ & USPH & USP16).
  pose proof (af_sp0_win RT AF Σ mE HartE) as SPW. pose proof (af_sp0_range RT AF Σ mE HartE) as SP0R.
  pose proof Hstk as (S1 & _ & _ & _). unfold GZ_STATE_SIZE in HAlo.
  split; [ul|]. split; [ul|]. split; [exact USPH|]. split; [exact USP16|]. split; [exact LOW|]. split; ul.
Qed.

(** 1.4: errno's cell at any env of this caller (law_errno_cellA at tp = TP_A). *)
Lemma uA_eca : forall c0 s0' m0 O0 sp0 lo0, env c0 s0' m0 O0 sp0 tp lo0 -> errno_cellA m0.
Proof using HenvE law_errno_cellA.
  intros c0 s0' m0 O0 sp0 lo0 E0. pose proof HenvE as (_ & HtpE & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ E0 HtpE) as ([e0 Er0] & _). exists e0.
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Er0. exact Er0.
Qed.

(** 1.4: a cell at or above lo (gzungetc's frame) is outside errno's cell (below lo, errno_cell_lawA). *)
Lemma uA_out_errno : forall y, lo <= y -> outside ERRNO_IV y.
Proof using HenvE law_errno_cellA.
  intros y Hy. pose proof HenvE as (HenvE0 & HtpE & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ HenvE0 HtpE) as (_ & _ & Hlo & _).
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Hlo. unfold ERRNO_IV. cbn [outside]. split; [clear - Hy Hlo; lia| exact I].
Qed.

(** In gzungetc's body: what the gz layer owns at the frame's sp, the client framed since the entry, the handle,
    the runtime at [Σ'], at most [crs] credits and [lvs] live chunks spent (gz_look's, then gz_fetch's too), and the
    live chunks kept. *)
Definition uA_inv (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m : mem) (g : G) : Prop :=
  envA Σ' c st m (owned (Some g)) (wz (usp + -192)) tp lo
  /\ frame c sE st mE m sp ERRNO_IV
  /\ gzh st m A (Some g) /\ gz_er (Some g) /\ g_mode g = GZ_READ /\ rd_ok rd_eof (Some g) st
  /\ ART RT Σ' m
  /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
  /\ rt_credit RT Σ - crs <= rt_credit RT Σ'
  /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lvs)%nat
  /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g0)) (owned (Some g)).

Lemma uA_sp' : bv_unsigned (wz (usp + -192)) = usp + -192.
Proof. pose proof uA_facts as (LOS & LO & SPH & _). apply unsigned_lit. unfold USTACK_TOP in SPH. lia. Qed.

(** gzungetc's return, after writes [W] inside its frame and what the handle owns: the contract's post. *)
Lemma uA_exit : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem)
    (g g' : G) (r : Z)
    (W : list (Z * Z)) (P : mem -> Prop) (F : bvmap 5 word) (fc : bv 32) (Pm : machine_state -> Prop) (cf : config),
  crs <= cr_of FGzungetc -> (lvs <= lv_of FGzungetc)%nat ->
  uA_inv crs lvs Σ' st m g -> stk asegs m (usp + -192) usp -> mat_stable PM' -> ASTA RT Σ' (pin PM' mo') Pm cf ->
  (forall ms, Pm ms -> evt asegs (gunA_ret lo usp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp F fc r W P m) ms) ->
  sub_fp W ((lo, usp) :: fp_of addr (owned (Some g))) ->
  (forall m', munch W m m' -> wmono asegs m m' -> ART RT Σ' m') ->
  (forall m', P m' -> munch W m m' -> wmono asegs m m' -> mem_inv asegs m' -> gzh st m' A (Some g')) ->
  gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st -> owned (Some g') = owned (Some g) ->
  gz_used g' <= gz_used g0 -> g_fd g' = g_fd g0 -> Z.min 0 (x_pos (g_x g0)) - 1 <= x_pos (g_x g') ->
  - 2 ^ 63 <= r < 2 ^ 63 -> frm0 fc ->
  implMA (mret (Some g', r)) st uA_Q cf.
Proof.
  intros crs lvs Σ' PM' mo' st m g g' r W P F fc Pm cf Hcrs Hlvs Hinv STKf HM' HA Hw Hsub AMW HG Her' Hm' Hrok' Eo
         Hused Hfd' Hxp' Hr Hfc.
  pose proof uA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & _).
  destruct Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (Lpop c st m (owned (Some g)) sp (wz (usp + -192)) tp lo sE mE (owned (Some g0)) Henv0 HenvE0
                ltac:(rewrite uA_sp'; lia) ltac:(rewrite uA_sp'; exact STKf)) as Henvsp.
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ' PM' mo' Pm _ cf HM' HA).
  { exact Hw. }
  intros c' HA'. exists Σ'.
  split; [| split; [exact FRS| split; [lia| split; [exact SP0| split; [exact VS0|
    split; [lia| cbn [fst]; rewrite Eo; exact LK]]]]]].
  destruct (asta_unpin RT Σ' PM' mo' _ c' HA') as [HA'' _].
  apply (asta_mono RT Σ' (fun _ => True) _ _ c' (asta_true RT Σ' PM' _ c' HA'')).
  intros ms (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MU & WM & MI & ST & HP).
  destruct (Lown c st m m' (owned (Some g)) sp tp lo Henvsp (munch_weaken _ _ _ _ Hsub MU) WM MI) as [Henv1 Hfr1].
  split.
  - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
    split; [cbn [fst]; rewrite Eo; split; [exact Henv1| split; [exact Htp| split; [exact Hlive| split; [exact Hcl|
              split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr1 (Z.le_refl _) (fun _ _ => I)))|].
    split; [apply keeps_nil|].
    cbn [fst snd].
    split; [| split; [exact Hrok'| split; [exact (uA_pot_rd g0 g' Hm0 Hm')| exact (uA_eca _ _ _ _ _ _ Henv1)]]].
    unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite gzw_wz; reflexivity| exact (HG m' HP MU WM MI)]|].
    split; [lia|]. split; [| exact (pf_api_read g' Her' Hm')].
    split; [intros E; discriminate E|]. intros ga gb E1 E2. injection E1 as <-. injection E2 as <-.
    split; [rewrite Hm', Hm0; reflexivity|]. split; [exact Hfd'|]. split; [lia| exact Hxp'].
  - cbn [ms_mem]. split; [exact (AMW m' MU WM)| split; [exact MI| exact ST]].
Qed.

(** The return right after a stretch that writes nothing: -1, the handle as it is. *)
Lemma uA_exit_same : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem)
    (g : G) (F : bvmap 5 word) (fc : bv 32) (Pm : machine_state -> Prop) (cf : config),
  crs <= cr_of FGzungetc -> (lvs <= lv_of FGzungetc)%nat ->
  uA_inv crs lvs Σ' st m g -> stk asegs m (usp + -192) usp -> mat_stable PM' -> ASTA RT Σ' (pin PM' mo') Pm cf ->
  (forall ms, Pm ms -> evt asegs (gunA_ret lo usp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp F fc (-1) []
                                    (fun _ => True) m) ms) ->
  gz_used g <= gz_used g0 -> g_fd g = g_fd g0 -> x_pos (g_x g0) <= x_pos (g_x g) -> frm0 fc ->
  implMA (mret (Some g, -1)) st uA_Q cf.
Proof.
  intros crs lvs Σ' PM' mo' st m g F fc Pm cf Hcrs Hlvs Hinv STKf HM' HA Hw Hused Hfd' Hxp' Hfc.
  pose proof Hinv as (_ & _ & Hgf & Her & Hm & Hrok & ART' & _ & SP0 & _).
  pose proof uA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  eapply (uA_exit crs lvs Σ' PM' mo' st m g g (-1) [] (fun _ => True) F fc Pm cf Hcrs Hlvs Hinv STKf HM' HA Hw);
    [intros x _; exact I| | | exact Her| exact Hm| exact Hrok| reflexivity| exact Hused| exact Hfd'| lia| lia| exact Hfc].
  - intros m' MU' WM'. apply (ART_of_munch RT AF Σ' m m' [] lo ART' LOW' MU' WM'). apply wclient_nil.
  - intros m' _ MU' WM' _.
    assert (KEEP : keeps asegs (fp_of addr (owned (Some g))) m m').
    { apply (disj_all_keeps asegs [] _ m m' MU' WM'). unfold disj_all. apply Forall_forall. intros iv _.
      cbv beta. cbn [disjoint_from]. exact I. }
    exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st st m m' _ g Hgf
             (proj1 (pf_api_read g Her Hm g eq_refl)) KEEP).
Qed.

(** [uA_exit] with the invariant's parts given one by one and gzungetc's whole budget: the return after a second
    callee (gz_error, after gz_look). *)
Lemma uA_exit_b : forall (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem) (g g' : G) (r : Z)
    (W : list (Z * Z)) (P : mem -> Prop) (F : bvmap 5 word) (fc : bv 32) (Pm : machine_state -> Prop) (cf : config),
  envA Σ' c st m (owned (Some g)) (wz (usp + -192)) tp lo -> frame c sE st mE m sp ERRNO_IV -> ART RT Σ' m ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> rt_vsh RT Σ' = rt_vsh RT Σ ->
  rt_credit RT Σ - cr_of FGzungetc <= rt_credit RT Σ' ->
  (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGzungetc)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g0)) (owned (Some g)) ->
  stk asegs m (usp + -192) usp -> mat_stable PM' -> ASTA RT Σ' (pin PM' mo') Pm cf ->
  (forall ms, Pm ms -> evt asegs (gunA_ret lo usp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp F fc r W P m) ms) ->
  sub_fp W ((lo, usp) :: fp_of addr (owned (Some g))) ->
  (forall m', munch W m m' -> wmono asegs m m' -> ART RT Σ' m') ->
  (forall m', P m' -> munch W m m' -> wmono asegs m m' -> mem_inv asegs m' -> gzh st m' A (Some g')) ->
  gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st -> owned (Some g') = owned (Some g) ->
  gz_used g' <= gz_used g0 -> g_fd g' = g_fd g0 -> Z.min 0 (x_pos (g_x g0)) - 1 <= x_pos (g_x g') ->
  - 2 ^ 63 <= r < 2 ^ 63 -> frm0 fc ->
  implMA (mret (Some g', r)) st uA_Q cf.
Proof.
  intros Σ' PM' mo' st m g g' r W P F fc Pm cf Henv Hfr ART' FRS SP0 VS0 CR LV LK STKf HM' HA Hw Hsub AMW HG Her' Hm'
         Hrok' Eo Hused Hfd' Hxp' Hr Hfc.
  pose proof uA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & _).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (Lpop c st m (owned (Some g)) sp (wz (usp + -192)) tp lo sE mE (owned (Some g0)) Henv0 HenvE0
                ltac:(rewrite uA_sp'; lia) ltac:(rewrite uA_sp'; exact STKf)) as Henvsp.
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ' PM' mo' Pm _ cf HM' HA).
  { exact Hw. }
  intros c' HA'. exists Σ'.
  split; [| split; [exact FRS| split; [exact CR| split; [exact SP0| split; [exact VS0|
    split; [exact LV| cbn [fst]; rewrite Eo; exact LK]]]]]].
  destruct (asta_unpin RT Σ' PM' mo' _ c' HA') as [HA'' _].
  apply (asta_mono RT Σ' (fun _ => True) _ _ c' (asta_true RT Σ' PM' _ c' HA'')).
  intros ms (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MU & WM & MI & ST & HP).
  destruct (Lown c st m m' (owned (Some g)) sp tp lo Henvsp (munch_weaken _ _ _ _ Hsub MU) WM MI) as [Henv1 Hfr1].
  split.
  - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
    split; [cbn [fst]; rewrite Eo; split; [exact Henv1| split; [exact Htp| split; [exact Hlive| split; [exact Hcl|
              split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr1 (Z.le_refl _) (fun _ _ => I)))|].
    split; [apply keeps_nil|].
    cbn [fst snd].
    split; [| split; [exact Hrok'| split; [exact (uA_pot_rd g0 g' Hm0 Hm')| exact (uA_eca _ _ _ _ _ _ Henv1)]]].
    unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite gzw_wz; reflexivity| exact (HG m' HP MU WM MI)]|].
    split; [lia|]. split; [| exact (pf_api_read g' Her' Hm')].
    split; [intros E; discriminate E|]. intros ga gb E1 E2. injection E1 as <-. injection E2 as <-.
    split; [rewrite Hm', Hm0; reflexivity|]. split; [exact Hfd'|]. split; [lia| exact Hxp'].
  - cbn [ms_mem]. split; [exact (AMW m' MU WM)| split; [exact MI| exact ST]].
Qed.

(** Writes inside gzungetc's frame and what the handle owns (or none), with the runtime state kept: the invariant
    for the new handle. *)
Lemma uA_inv_write : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g g' : G) (W : list (Z * Z)),
  uA_inv crs lvs Σ' st m g -> stk asegs m (usp + -192) usp ->
  munch W m m' -> sub_fp W ((lo, usp) :: fp_of addr (owned (Some g))) -> wmono asegs m m' -> mem_inv asegs m' ->
  (forall m'', munch W m m'' -> wmono asegs m m'' -> ART RT Σ' m'') ->
  gzh st m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st ->
  owned (Some g') = owned (Some g) ->
  uA_inv crs lvs Σ' st m' g'.
Proof.
  intros crs lvs Σ' st m m' g g' W Hinv STKf MU Hsub WM MI AMW Hgf' Her' Hm' Hrok' Eo.
  pose proof uA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & _).
  destruct Hinv as (Henv & Hfr & _ & _ & _ & _ & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof (Lpop c st m (owned (Some g)) sp (wz (usp + -192)) tp lo sE mE (owned (Some g0)) Henv0 HenvE0
                ltac:(rewrite uA_sp'; lia) ltac:(rewrite uA_sp'; exact STKf)) as Henvsp.
  destruct (Lown c st m m' (owned (Some g)) sp tp lo Henvsp (munch_weaken _ _ _ _ Hsub MU) WM MI) as [Henv1 Hfr1].
  assert (Henv2 : env c st m' (owned (Some g)) (wz (usp + -192)) tp lo).
  { apply (Lpush c st m' m' (owned (Some g)) sp (wz (usp + -192)) tp lo Henv1); [rewrite uA_sp'; lia| | | exact MI].
    - apply munch_refl.
    - apply wmono_refl. }
  rewrite <- Eo in Henv2, Hlive, Hbd, LK.
  refine (conj _ (conj (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr1 (Z.le_refl _) (fun _ _ => I)))
            (conj Hgf' (conj Her' (conj Hm' (conj Hrok'
            (conj (AMW m' MU WM) (conj FRS (conj SP0 (conj VS0 (conj CR (conj LV LK)))))))))))).
  split; [exact Henv2| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]].
Qed.

(** The handle's fd is the entry's, its position no lower (gz_step's fd and x.pos conjuncts). *)
Definition uA_from (g : G) : Prop := g_fd g = g_fd g0 /\ x_pos (g_x g0) <= x_pos (g_x g).

Lemma uA_from_upd : forall (g : G) k, uA_from g -> 0 <= k -> uA_from (sk_upd g k).
Proof. intros g k [H1 H2] Hk. split; [exact H1| cbn [sk_upd set_pos set_x g_x x_pos]; lia]. Qed.

(** What a push leaves of what the handle owns. *)
Lemma uA_own_e : forall (g : G), 0 < g_size g -> zlen (b_data (g_out g)) = 2 * g_size g ->
  owned (Some (ug_e ch g)) = owned (Some g).
Proof.
  intros g Hs Hl. cbn [GzContracts.owned]. unfold gz_allocs, gz_owned, buf_allocs, z_allocs, ug_e.
  cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_self g_size g_in g_out g_path g_msg g_strm b_ptr
       b_data].
  rewrite zlen_lset1 by lia. reflexivity.
Qed.

Lemma uA_own_i : forall (g : G), 0 < x_next (g_x g) <= zlen (b_data (g_out g)) ->
  owned (Some (ug_i ch g)) = owned (Some g).
Proof.
  intros g Hn. cbn [GzContracts.owned]. unfold gz_allocs, gz_owned, buf_allocs, z_allocs, ug_i.
  cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_x x_next g_self g_size g_in g_out g_path g_msg
       g_strm b_ptr b_data].
  rewrite zlen_lset1 by lia. reflexivity.
Qed.

(** A stretch that writes nothing: the invariant at the new memory. *)
Lemma uA_inv_same : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g : G),
  uA_inv crs lvs Σ' st m g -> stk asegs m (usp + -192) usp -> munch [] m m' -> wmono asegs m m' -> mem_inv asegs m' ->
  uA_inv crs lvs Σ' st m' g.
Proof.
  intros crs lvs Σ' st m m' g Hinv STKf MU WM MI.
  pose proof uA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hinv as (_ & _ & Hgf & Her & Hm & Hrok & ART' & _ & SP0 & _).
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  assert (KEEP : keeps asegs (fp_of addr (owned (Some g))) m m').
  { apply (disj_all_keeps asegs [] _ m m' MU WM). unfold disj_all. apply Forall_forall. intros iv _.
    cbv beta. cbn [disjoint_from]. exact I. }
  eapply (uA_inv_write crs lvs Σ' st m m' g g [] Hinv STKf MU);
    [intros x _; exact I| exact WM| exact MI| | | exact Her| exact Hm| exact Hrok| reflexivity].
  - intros m'' MU' WM'. apply (ART_of_munch RT AF Σ' m m'' [] lo ART' LOW' MU' WM'). apply wclient_nil.
  - exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st st m m' _ g Hgf
             (proj1 (pf_api_read g Her Hm g eq_refl)) KEEP).
Qed.

(** The frame's stack from its cells (any of the three frame shapes). *)
Lemma uA_stkS : forall (m : mem) j0 j8 j16 j24 j32 j40 j48 j56 j72,
  rw_cells asegs m (usp + -192) (gunA_frS A ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j16 j24 j32 j40 j48 j56 j72) ->
  stk asegs m (usp + -192) usp.
Proof.
  intros m j0 j8 j16 j24 j32 j40 j48 j56 j72 FR.
  pose proof (stk_of_rw_cells asegs _ _ _ FR) as S. unfold gunA_frS in S. cbn [cells_size csize Nat.add] in S.
  replace (usp + -192 + Z.of_nat 192) with usp in S by lia. exact S.
Qed.

(** The handle's head as the walks take it ([gunA_hd]: junk and again as word cells), and the rest of the relation. *)
Lemma uA_rel : forall (st : St) (m : mem) (g : G), gzh st m A (Some g) -> g_mode g = GZ_READ ->
  exists nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2,
    rw_cells asegs m A
      (gunA_hd (x_have (g_x g)) nxt (x_pos (g_x g)) GZ_READ (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g)
               inp outp (g_direct g) (g_junk g) how (g_again g) start eof past (g_level g) (g_strategy g) rst skip
               (g_err g) (msg_addr addr g) (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1)
    /\ rw_cells asegs m A
         (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g)
                  (g_want g) inp outp (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip (g_seek g)
                  (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1)
    /\ rw_cells asegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
    /\ gz_fields addr g inp outp nxt start skip ni no how eof past rst ao
    /\ gz_mem asegs addr dblocks iblocks m g inp outp ni
    /\ gz_zstate asegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to
    /\ ivs_disjoint (gz_fp addr dblocks iblocks g)
    /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g)
    /\ A = addr (g_self g) /\ gz_ok g /\ (16 <= length pad0)%nat
    /\ how = g_how g /\ eof = g_eof g /\ past = g_past g /\ skip = g_skip g.
Proof.
  intros st m g [[Hfile Hrel] Hok] Hm. destruct (Hok g eq_refl) as (Hgok & _ & _).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  pose proof Hf as (_ & _ & _ & Hfrd & _ & Eskip & _). destruct (Hfrd Hm) as (_ & Ehw & Eef & Eps).
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split.
  { pose proof (PGzlookA.glk_hd_ofA g m A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hhead) as GH.
    rewrite Hm in GH. unfold gunA_hd. unfold RLook.glk_hd in GH. exact GH. }
  split; [exact Hhead|]. split; [exact Hzs|]. split; [exact Hf|]. split; [exact Hmem|].
  split; [exact Hz|]. split; [exact Hdisj|]. split; [exact Hrng|]. split; [exact Hfile|].
  split; [exact Hgok|]. split; [eapply GzHead14.head_cells_pad0_len; exact Hhead|].
  split; [exact Ehw|]. split; [exact Eef|]. split; [exact Eps| exact Eskip].
Qed.

(** The push at [GUNA_P]: the byte at the end of out, before x.next, or no room (gz_error, or a pending serious
    error kept). *)
Lemma uA_push : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem)
    (g : G) (j0 j8 j16 j24 j32 j40 j48 j56 j72 : list byte)
    (xra t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 : word)
    (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs <= cr_of FGzungetc -> (lvs <= lv_of FGzungetc)%nat ->
  (x_have (g_x g) <> 0 ->
   crs + cr_of FGz_error <= cr_of FGzungetc /\ (lvs + lv_of FGz_error <= lv_of FGzungetc)%nat) ->
  uA_inv crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -192)
    (gunA_frS A ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j16 j24 j32 j40 j48 j56 j72) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (mkR xra (wz (usp + -192)) gp tp t0 t1 t2 x0 (wz A) a0 a1 a2 a3 a4 a5 a6 a7 (wz SHB) (wz (A ≫ 3))
                 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 (wz ch)) F (wz GUNA_P) fc None m (seg_rom asegs))) cf ->
  g_size g <> 0 -> gz_used g <= gz_used g0 -> uA_from g -> - POS_MAX < x_pos (g_x g) ->
  0 <= ch < 2 ^ 31 -> frm0 fc ->
  implMA (un_push gops ch g) st uA_Q cf.
Proof.
  intros crs lvs Σ' PM' mo' st m g j0 j8 j16 j24 j32 j40 j48 j56 j72 xra t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x4 x5 x6 x7
         x8 x9 x10 x11 t3 t4 t5 F fc cf Hcrs Hlvs Hbud Hinv FR HM' HFD HA Hs Hused [Hfd0 Hxp0] Hp1 Hc Hfc.
  pose proof uA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hres as (Hfk1 & Hfk2 & Hfk3 & Hc0 & Hcf0 & Hc1 & Hc2 & Hl2).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite uA_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (uA_stkS m _ _ _ _ _ _ _ _ _ FR) as STKf.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (uA_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & L16 & Ehw & Eef & Eps
    & Esk).
  pose proof Hgf as [_ Hok]. destruct (Hok g eq_refl) as (_ & HA' & HA63).
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & Ok26).
  unfold POS_MAX in Ok3, Hp1.
  assert (Hol : out_live g) by (split; [exact Hs| left; exact Hm]).
  pose proof Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  destruct (F2 Hol) as (op & Eop & Eoutp).
  pose proof Hmem as (_ & Mout & _). specialize (Mout Hol).
  assert (Elo : zlen (b_data (g_out g)) = 2 * g_size g) by (rewrite (Ok23 Hol), Hm; reflexivity).
  assert (HS30 : 0 < g_size g < 2 ^ 30) by (destruct Hsize as [E|E]; lia).
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as Hbelow.
  change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (Hin_out : In (addr op, addr op + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
  { apply in_gzfp_owned. apply (in_fp addr _ (op, zlen (b_data (g_out g)))). apply in_owned_out; [exact Hs| exact Eop]. }
  assert (Bo : addr op + zlen (b_data (g_out g)) <= lo).
  { rewrite Forall_forall in Hbelow. exact (Hbelow _ Hin_out). }
  assert (Ro : 0 < addr op /\ addr op + zlen (b_data (g_out g)) < 2 ^ 63).
  { pose proof Hrng as R. rewrite Forall_forall in R. exact (R _ Hin_out). }
  destruct (ug_push_sep addr dblocks iblocks g op Hs Eop Hdisj) as [DO _].
  assert (INO : In (outp, 2 * g_size g) (rt_live RT Σ')).
  { rewrite Forall_forall in Hlive. pose proof (Hlive _ (in_cons _ _ _ (in_owned_out dblocks iblocks g op Hs Eop))) as H.
    cbn [fst snd] in H. rewrite Elo, <- Eoutp in H. exact H. }
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  rewrite <- Hfile in DO. rewrite <- Eoutp in DO, Bo, Ro. rewrite Elo in DO, Bo, Ro.
  (* what a push writes is inside what the handle owns, and stays client-writable at the runtime *)
  assert (Hsub : sub_fp [(A, A + 136); (outp, outp + 2 * g_size g)] ((lo, usp) :: fp_of addr (owned (Some g)))).
  { intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
    change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
    pose proof (outside_mem _ _ _ _ (in_gzfp_self addr dblocks iblocks g) Hx) as X1.
    pose proof (outside_mem _ _ _ _ Hin_out Hx) as X2.
    rewrite <- Hfile, <- Eoutp, Elo in *. unfold GZ_STATE_SIZE in *. split; [lia| split; [lia| exact I]]. }
  assert (AMW : forall m', munch [(A, A + 136); (outp, outp + 2 * g_size g)] m m' -> wmono asegs m m' -> ART RT Σ' m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ' m m' _ lo ART' LOW' MU' WM').
    apply wclient_cons; [| apply wclient_cons; [| apply wclient_nil]]; intros x Hx; right; right; left;
      [exists A, 248; split; [exact INA| unfold GZ_STATE_SIZE in *; lia] | exists outp, (2 * g_size g); split; [exact INO| lia]]. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo', DO.
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Eh0|Eh0].
  - (* the byte at the end of out *)
    rewrite (un_push_e gops ch g Eh0). rewrite gret_mret.
    rewrite Eh0 in GH.
    eapply (uA_exit crs lvs Σ' PM' mo' st m g (ug_e ch g) ch [(A, A + 136); (outp, outp + 2 * g_size g)]
              (fun m' => rw_cells asegs m' A
                           (gunA_hd 1 (outp + 2 * g_size g - 1) (x_pos (g_x g) - 1) GZ_READ (g_fd g)
                              (addr (fst (g_path g))) (g_size g) (g_want g) inp outp (g_direct g) (g_junk g) how
                              (g_again g) start eof 0 (g_level g) (g_strategy g) rst skip (g_err g) (msg_addr addr g)
                              (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1)
                         /\ u8arr asegs m' outp (upd (gz_bytes (b_data (g_out g))) (Z.to_nat (2 * g_size g - 1))
                                                   (Z_to_bv 8 ch)))
              F fc _ cf ltac:(lia) ltac:(lia) Hinv STKf HM' HA).
    + intros ms <-.
      eapply (gunA_wp_empty RT AF);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART' | exact LOW'
              | exact INA | exact INO | exact FR | exact STK | exact GH | exact Mout | exact MI
              | (unfold gz_bytes; rewrite length_map; exact Elo) | lia].
    + exact Hsub.
    + exact AMW.
    + intros m' (GH' & U') MU WM MI'.
      assert (Hf' : gz_fields addr (ug_e ch g) inp outp (outp + 2 * g_size g - 1) start skip ni no how eof 0 rst ao).
      { pose proof (ug_e_fields addr ch g inp outp nxt start skip ni no how eof past rst ao Hfields Hm) as H.
        replace (outp + (g_size g * 2 - 1)) with (outp + 2 * g_size g - 1) in H by lia. exact H. }
      assert (U2 : u8arr asegs m' outp (gz_bytes (b_data (g_out (ug_e ch g))))).
      { unfold ug_e. cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_out b_data].
        rewrite gz_bytes_lset1 by lia. rewrite byte_land255.
        replace (g_size g * 2 - 1) with (2 * g_size g - 1) by lia. exact U'. }
      assert (Elen : zlen (b_data (g_out (ug_e ch g))) = zlen (b_data (g_out g))).
      { unfold ug_e. cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_out b_data].
        apply zlen_lset1. lia. }
      split; [split; [exact Hfile|]|].
      * assert (GH'' : rw_cells asegs m' A
                         (gz_head (x_have (g_x (ug_e ch g))) (outp + 2 * g_size g - 1) (x_pos (g_x (ug_e ch g)))
                            (g_mode (ug_e ch g)) (g_fd (ug_e ch g)) (addr (fst (g_path (ug_e ch g))))
                            (g_size (ug_e ch g)) (g_want (ug_e ch g)) inp outp (g_direct (ug_e ch g)) how start eof 0
                            (g_level (ug_e ch g)) (g_strategy (ug_e ch g)) rst skip (g_seek (ug_e ch g))
                            (g_err (ug_e ch g)) (msg_addr addr (ug_e ch g)) (pad0_14 (ug_e ch g) pad0) pad1)).
        { apply PGzlookA.glk_hd_toA; [exact Hm| exact L16|].
          change (msg_addr addr (ug_e ch g)) with (msg_addr addr g).
          unfold ug_e. cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_x x_have x_pos g_mode g_fd
                            g_path g_size g_want g_direct g_junk g_again g_level g_strategy g_seek g_err].
          rewrite Hm. unfold gunA_hd in GH'. unfold RLook.glk_hd. exact GH'. }
        rewrite Hfile in Hzs, Hz, GH'', MU |- *. rewrite <- Elo in MU.
        exact (ug_rel_push asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
                 m m' g (ug_e ch g) (outp + 2 * g_size g - 1) inp outp start skip ni no ti to how eof 0 rst ao pad0 pad1
                 p1 p2 nxt past op Hfields Hmem Hzs Hz Hdisj Hrng Hs Eop Eoutp MU WM GH'' U2 Hf' Eain
                 eq_refl eq_refl eq_refl Elen eq_refl eq_refl eq_refl eq_refl eq_refl).
      * intros g1 E. injection E as <-. split; [exact (ug_e_ok ch g Hgok Hm Hs ltac:(unfold POS_MAX; lia))| split; lia].
    + exact (ug_e_er ch g Her Hm Hs).
    + exact Hm.
    + exact (sk_rd_same rd_eof g (ug_e ch g) st Hrok eq_refl eq_refl).
    + exact (uA_own_e g ltac:(lia) Elo).
    + assert (Eu : gz_used (ug_e ch g) = gz_used g - 1)
        by (unfold gz_used, ug_e; cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_x x_pos g_seek
                                       g_skip]; lia).
      lia.
    + exact Hfd0.
    + unfold ug_e. cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_x x_pos]. lia.
    + lia.
    + exact Hfc.
  - destruct (Hbud Eh0) as [Hcre Hlve].
    destruct (Z.eq_dec (x_have (g_x g)) (g_size g * 2)) as [Efull|Enf].
    + (* no room *)
      rewrite Efull in GH. replace (g_size g * 2) with (2 * g_size g) in GH by lia.
      assert (Hed : (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) \/ (g_err g <> Z_OK /\ g_err g <> Z_BUF_ERROR))
        by (unfold Z_OK, Z_BUF_ERROR; lia).
      destruct Hed as [Heok|[Hne1 Hne2]].
      2: { (* a serious error pending: -1, the error kept *)
        rewrite (un_push_keep gops ch g Eh0 Efull Hne1 Hne2).
        eapply sk_gbind; first [exact gbind_mbind | exact Hnobs | idtac].
        eapply sk_gret; first [exact gret_mret | idtac]. cbv beta. rewrite gret_mret.
        eapply (uA_exit_same crs lvs Σ' PM' mo' st m g F fc _ cf ltac:(lia) ltac:(lia) Hinv STKf HM' HA);
          [ intros ms <-; eapply (gunA_wp_keep RT AF);
              first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
                    | exact INA | exact FR | exact STK | exact GH | exact MI
                    | (unfold Z_OK in Hne1; exact Hne1) | (unfold Z_BUF_ERROR in Hne2; exact Hne2)
                    | (unfold in_int in Ok18; lia) | lia]
          | exact Hused | exact Hfd0 | exact Hxp0 | exact Hfc ]. }
      (* gz_error(state, Z_DATA_ERROR, "out of room to push characters"), then -1 *)
      rewrite (un_push_full gops ch g Eh0 Efull Heok), gbind_mbind.
      destruct (F1 Hs) as (pi & Epi & Einp).
      destruct (Hz1 Hs) as (i & Ezi).
      pose proof Hmem as (_ & _ & _ & Hpath & _).
      pose proof (gz_fp_rlive addr dblocks iblocks g pi op i Hs Epi Eop Ezi) as Efp.
      assert (HOr : Forall (fun iv => addr (g_self g) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g))
                           (fp_of addr (rerr_rest iblocks g pi op i))).
      { pose proof Hdisj as D. rewrite Efp in D. cbn [ivs_disjoint] in D. destruct D as [D _].
        rewrite Forall_forall in D |- *. intros iv Hiv.
        unfold rerr_rest, fp_of in Hiv. rewrite map_app in Hiv. cbn [map app fst snd] in Hiv.
        assert (Hiv' : In iv ((addr pi, addr pi + zlen (b_data (g_in g))) :: (addr op, addr op + zlen (b_data (g_out g)))
                              :: (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                              :: fp_of addr (msg_allocs g) ++ fp_of addr (iblocks i))).
        { destruct Hiv as [E|[E|[E|E]]]; [left; exact E| right; left; exact E| right; right; left; exact E|].
          right; right; right. apply in_or_app. right. exact E. }
        pose proof (D iv Hiv') as D'. cbv beta in D'. cbn [fst snd] in D'. exact D'. }
      assert (Hmr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
      { intros p bs E. pose proof Hrng as R. rewrite Forall_forall in R.
        pose proof (R _ (in_gzfp_owned addr dblocks iblocks g _ (in_fp addr _ _ (in_owned_msg dblocks iblocks g p bs E))))
          as R1.
        cbn [fst snd] in R1. unfold zlen in R1. lia. }
      pose proof (rerr_perm dblocks iblocks g pi op i Hs Epi Eop Ezi) as P1.
      (* to gz_error's call *)
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
      { intros ms <-.
        eapply (gunA_wp_full RT AF);
          first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
                | exact INA | exact FR | exact GH | exact MI
                | (unfold Z_OK, Z_BUF_ERROR in Heok; exact Heok) | lia]. }
      intros c2 HA2x.
      destruct (ASTA_unpack RT Σ' _ _ c2 HA2x) as (ms2 & (a3' & a4' & a5' & a6' & a7' & ->) & HA2).
      clear HA2x.
      pose proof (ERRA g Z_DATA_ERROR (Some msg_no_room) GUNA_MSG (rerr_rest iblocks g pi op i)
                    nxt inp outp start skip how eof past rst pad0 pad1 ltac:(unfold in_int, Z_DATA_ERROR; lia) Ok18
                    ltac:(rewrite <- Hfile; exact HA') ltac:(rewrite <- Hfile; exact HA63) Ok25
                    ltac:(unfold rerr_rest; cbn [app]; right; right; left; reflexivity)
                    ltac:(unfold rerr_rest; rewrite length_app; cbn [length]; pose proof (Hiblen i); lia) HOr Hmok Hmr)
        as EC.
      cbv zeta in EC. rewrite <- Hfile in EC. rewrite Hpce in EC.
      eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames). 16: exact HA2.
      * exact EC.
      * (* the env, in gz_error's order of what is owned *)
        assert (LB1 : (length (rt_live RT Σ') <= length (cl_live c)
                         + length ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ rerr_rest iblocks g pi op i))%nat)
          by (rewrite <- (Permutation_length P1); exact Hbd).
        exact (conj (Lperm _ _ _ _ _ _ _ _ P1 Henv0) (conj Htp (conj (Permutation_Forall P1 Hlive)
                 (conj Hcl (conj Hcf LB1))))).
      * cbv beta iota. split; [exact Hhead|]. split; [exact (conj (proj1 Hpath) Ok24)|].
        split; [reflexivity|]. split; [rewrite gzw_wz; reflexivity|].
        split; [exact (uA_msg_cstr m MI)|]. split; [exact uA_msg_ro|].
        split; [vm_compute; intros Hc0'; discriminate Hc0'|]. split; [reflexivity|].
        split; [unfold GUNA_MSG; lia|]. split; [change (zlen msg_no_room) with 30; unfold GUNA_MSG, SEGTOP_A; lia|].
        split; [intros _; exact uA_lit|].
        intros _. exists (gz_bytes [0]). split; [exact uA_msg_slack|].
        split; vm_compute; intros Hc0'; discriminate Hc0'.
      * constructor.
      * rewrite uA_sp'. pose proof Hstk as (_ & _ & _ & Hs4). lia.
      * rewrite uA_sp'. clear - USP16. Z.div_mod_to_equations. lia.
      * exact Hfc.
      * exact (pin_fdfs_only PM' mo' HFD).
      * exact (pin_mat_stable PM' mo' HM').
      * exact ART'.
      * unfold call_ok. rewrite uA_sp'. split; [exact STK|]. split; [exact LOW'|]. split; [ul|]. split; [ul|].
        clear - USP16. Z.div_mod_to_equations. lia.
      * rewrite uA_sp', (rt_ceil_vsh RT Σ Σ' VS0). lia.
      * rewrite FRS. lia.
      * lia.
      * lia.
      * intros g2 st2 cf2 (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2). cbv beta in LK2.
        destruct (ASTA_unpack RT Σ2 _ _ cf2 HC) as (ms2' & (Hpost & Haft) & HC'). clear HC.
        unfold gz_post in Hpost.
        destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fcc2 & m2 &
                           -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
        destruct Hres2 as (Herr' & Hmo' & _ & GH2 & Hmsg2).
        cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite uA_sp' in STK2.
        rewrite ret_pc_even in HC' by (unfold GUNA_RE; lia).
        cbv beta. rewrite gret_mret.
        pose proof Herr' as (have' & err' & msg' & -> & _ & _).
        (* the env back in the handle's order of what is owned; the frame; gzungetc's own frame kept *)
        pose proof Henv2 as (Henv2a & Htp2 & Hlive2 & Hcl2 & Hcf2 & Hbd2).
        pose proof (rerr_perm' dblocks iblocks g have' err' msg' pi op i Hs Epi Eop Ezi) as P2. cbv zeta in P2.
        assert (Henv3 : envA Σ2 c st2 m2 (owned (Some (set_msg msg' (set_err err' (set_have have' g)))))
                          (wz (usp + -192)) tp lo).
        { assert (LB2 : (length (rt_live RT Σ2) <= length (cl_live c)
                           + length (owned (Some (set_msg msg' (set_err err' (set_have have' g))))))%nat)
            by (rewrite <- (Permutation_length P2); exact Hbd2).
          exact (conj (Lperm _ _ _ _ _ _ _ _ P2 Henv2a) (conj Htp2 (conj (Permutation_Forall P2 Hlive2)
                   (conj Hcl2 (conj Hcf2 LB2))))). }
        pose proof (Lmono c st st2 m m2 sp (wz (usp + -192)) [] ERRNO_IV Hfr2 ltac:(rewrite uA_sp'; lia) (fun _ _ => I)) as Fr2.
        assert (FR2 : rw_cells asegs m2 (usp + -192)
                        (gunA_frS A ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j16 j24 j32 j40 j48 j56 j72)).
        { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq.
          apply (Labove c st st2 m m2 (wz (usp + -192)) [] yq Hfr2); [rewrite uA_sp'; lia| exact I]. }
        (* the handle after gz_error *)
        rewrite Hfile in Hzs, Hz, GH2, Hk2, Hmsg2.
        assert (Hrel2 : gz_rel asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m2 (addr (g_self g))
                          (set_msg msg' (set_err err' (set_have have' g)))).
        { exact (rerr_rel asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzri m m2 g
                   (set_msg msg' (set_err err' (set_have have' g))) Z_DATA_ERROR pi op i nxt inp outp start skip ni no ti to
                   how eof past rst ao pad0 pad1 p1 p2 Hs Hm Eh0 Eain Epi Eop Ezi Hzs Hfields Hmem Hz Hdisj Hrng Hk2
                   Herr' GH2 Hmsg2). }
        assert (Hgf2 : gzh st2 m2 A (Some (set_msg msg' (set_err err' (set_have have' g))))).
        { split; [split; [exact Hfile| rewrite Hfile; exact Hrel2]|]. intros g1 E. injection E as <-.
          split; [exact (rerr_ok g _ Z_DATA_ERROR Hgok Herr' ltac:(unfold in_int, Z_DATA_ERROR; lia))| split; lia]. }
        assert (Her2 : gz_er (Some (set_msg msg' (set_err err' (set_have have' g))))) by exact (rerr_er g _ Her Hm Herr' Hmo').
        assert (Hrok2 : rd_ok rd_eof (Some (set_msg msg' (set_err err' (set_have have' g)))) st2).
        { intros g1 E Hm1. injection E as <-. eapply rd_frame; [exact Hfr2|]. exact (Hrok g eq_refl Hm). }
        (* the return: -1 *)
        eapply (uA_exit_b Σ2 (fun _ => True) (cfg_model cf2) st2 m2 (set_msg msg' (set_err err' (set_have have' g)))
                  (set_msg msg' (set_err err' (set_have have' g))) (-1) [] (fun _ => True) FF2 fcc2 _ cf2 Henv3
                  (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2) ART2).
        -- rewrite FRS2. exact FRS.
        -- rewrite SP2. exact SP0.
        -- rewrite VS2. exact VS0.
        -- lia.
        -- lia.
        -- exact (live_keep_trans _ _ _ _ _ _ _ LK (live_keep_perm_r _ _ _ _ _ _ P2 (live_keep_perm_l _ _ _ _ _ _ P1 LK2))).
        -- exact (uA_stkS m2 _ _ _ _ _ _ _ _ _ FR2).
        -- exact mat_stable_true.
        -- exact (asta_pin RT Σ2 _ _ cf2 HC').
        -- intros ms <-. eapply gunA_wre;
             first [exact FR2 | exact STK2 | exact MI2 | exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS
                   | exact LO | exact SPH].
        -- intros x _. exact I.
        -- intros m' MU' WM'. apply (ART_of_munch RT AF Σ2 m2 m' [] lo ART2 ltac:(rewrite SP2; exact LOW') MU' WM').
           apply wclient_nil.
        -- intros m' _ MU' WM' _.
           assert (KEEP : keeps asegs (fp_of addr (owned (Some (set_msg msg' (set_err err' (set_have have' g)))))) m2 m').
           { apply (disj_all_keeps asegs [] _ m2 m' MU' WM'). unfold disj_all. apply Forall_forall. intros iv _.
             cbv beta. cbn [disjoint_from]. exact I. }
           exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st2 st2 m2 m' _ _ Hgf2
                    (proj1 (pf_api_read _ Her2 Hm _ eq_refl)) KEEP).
        -- exact Her2.
        -- exact Hm.
        -- exact Hrok2.
        -- reflexivity.
        -- exact Hused.
        -- exact Hfd0.
        -- cbn [set_msg set_err set_have set_x g_x x_pos]. lia.
        -- lia.
        -- exact Hfc2.
    + (* the byte before x.next *)
      specialize (Hhv Eh0).
      assert (HH : 0 < x_have (g_x g) < g_size g * 2) by lia.
      assert (Hn0 : x_next (g_x g) <> 0) by lia.
      rewrite (un_push_i gops ch g Eh0 Enf Hn0). rewrite gret_mret.
      pose proof (F3 Hol (fun _ => Eh0)) as Enxt.
      eapply (uA_exit crs lvs Σ' PM' mo' st m g (ug_i ch g) ch [(A, A + 136); (outp, outp + 2 * g_size g)]
                (fun m' => rw_cells asegs m' A
                             (gunA_hd (x_have (g_x g) + 1) (nxt - 1) (x_pos (g_x g) - 1) GZ_READ (g_fd g)
                                (addr (fst (g_path g))) (g_size g) (g_want g) inp outp (g_direct g) (g_junk g) how
                                (g_again g) start eof 0 (g_level g) (g_strategy g) rst skip (g_err g) (msg_addr addr g)
                                (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1)
                           /\ u8arr asegs m' outp (upd (gz_bytes (b_data (g_out g))) (Z.to_nat (nxt - 1 - outp))
                                                     (Z_to_bv 8 ch)))
                F fc _ cf ltac:(lia) ltac:(lia) Hinv STKf HM' HA).
      * intros ms <-.
        eapply (gunA_wp_insert RT AF);
          first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
                | exact LOW' | exact INA | exact INO | exact FR | exact STK | exact GH | exact Mout | exact MI
                | (unfold gz_bytes; rewrite length_map; exact Elo) | lia].
      * exact Hsub.
      * exact AMW.
      * intros m' (GH' & U') MU WM MI'.
        pose proof (ug_i_fields addr ch g inp outp nxt start skip ni no how eof past rst ao Hfields Hm Hs Eh0) as Hf'.
        assert (U2 : u8arr asegs m' outp (gz_bytes (b_data (g_out (ug_i ch g))))).
        { unfold ug_i. cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_out g_x x_next b_data].
          rewrite gz_bytes_lset1 by lia. rewrite byte_land255.
          replace (x_next (g_x g) - 1) with (nxt - 1 - outp) by lia. exact U'. }
        assert (Elen : zlen (b_data (g_out (ug_i ch g))) = zlen (b_data (g_out g))).
        { unfold ug_i. cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_out g_x x_next b_data].
          apply zlen_lset1. lia. }
        split; [split; [exact Hfile|]|].
        -- assert (GH'' : rw_cells asegs m' A
                            (gz_head (x_have (g_x (ug_i ch g))) (nxt - 1) (x_pos (g_x (ug_i ch g)))
                               (g_mode (ug_i ch g)) (g_fd (ug_i ch g)) (addr (fst (g_path (ug_i ch g))))
                               (g_size (ug_i ch g)) (g_want (ug_i ch g)) inp outp (g_direct (ug_i ch g)) how start eof 0
                               (g_level (ug_i ch g)) (g_strategy (ug_i ch g)) rst skip (g_seek (ug_i ch g))
                               (g_err (ug_i ch g)) (msg_addr addr (ug_i ch g)) (pad0_14 (ug_i ch g) pad0) pad1)).
           { apply PGzlookA.glk_hd_toA; [exact Hm| exact L16|].
             change (msg_addr addr (ug_i ch g)) with (msg_addr addr g).
             unfold ug_i. cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_x x_have x_pos g_mode g_fd
                               g_path g_size g_want g_direct g_junk g_again g_level g_strategy g_seek g_err].
             rewrite Hm. unfold gunA_hd in GH'. unfold RLook.glk_hd. exact GH'. }
           rewrite Hfile in Hzs, Hz, GH'', MU |- *. rewrite <- Elo in MU.
           exact (ug_rel_push asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
                    m m' g (ug_i ch g) (nxt - 1) inp outp start skip ni no ti to how eof 0 rst ao pad0 pad1
                    p1 p2 nxt past op Hfields Hmem Hzs Hz Hdisj Hrng Hs Eop Eoutp MU WM GH'' U2 Hf' Eain
                    eq_refl eq_refl eq_refl Elen eq_refl eq_refl eq_refl eq_refl eq_refl).
        -- intros g1 E. injection E as <-.
           split; [exact (ug_i_ok ch g Hgok Her Hm HH ltac:(unfold POS_MAX; lia))| split; lia].
      * exact (ug_i_er ch g Her Hm Eh0).
      * exact Hm.
      * exact (sk_rd_same rd_eof g (ug_i ch g) st Hrok eq_refl eq_refl).
      * exact (uA_own_i g ltac:(lia)).
      * assert (Eu : gz_used (ug_i ch g) = gz_used g - 1)
          by (unfold gz_used, ug_i; cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_x x_pos g_seek
                                         g_skip]; lia).
        lia.
      * exact Hfd0.
      * unfold ug_i. cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_x x_pos]. lia.
      * lia.
      * exact Hfc.
Qed.

Lemma uA_stkL : forall (m : mem) cc j0 w8 w16 w24,
  rw_cells asegs m (usp + -192) (gunA_frL A ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 cc j0 w8 w16 w24) ->
  stk asegs m (usp + -192) usp.
Proof.
  intros m cc j0 w8 w16 w24 FR.
  pose proof (stk_of_rw_cells asegs _ _ _ FR) as S. unfold gunA_frL in S. cbn [cells_size csize Nat.add] in S.
  replace (usp + -192 + Z.of_nat 192) with usp in S by lia. exact S.
Qed.

Lemma uA_stkE : forall (m : mem) j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80,
  rw_cells asegs m (usp + -192)
    (gunA_frE ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80) ->
  stk asegs m (usp + -192) usp.
Proof.
  intros m j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 FR.
  pose proof (stk_of_rw_cells asegs _ _ _ FR) as S. unfold gunA_frE in S. cbn [cells_size csize Nat.add] in S.
  replace (usp + -192 + Z.of_nat 192) with usp in S by lia. exact S.
Qed.

(** The skip loop's exit (X): c < 0 gives -1, otherwise the push. *)
Lemma uA_kexit : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem)
    (g : G) (j0 : list byte)
    (w8 w16 w24 xra t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs <= cr_of FGzungetc -> (lvs <= lv_of FGzungetc)%nat ->
  (x_have (g_x g) <> 0 ->
   crs + cr_of FGz_error <= cr_of FGzungetc /\ (lvs + lv_of FGz_error <= lv_of FGzungetc)%nat) ->
  uA_inv crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -192) (gunA_frL A ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ch j0 w8 w16 w24) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (mkR xra (wz (usp + -192)) gp tp t0 t1 t2 x0 (wz A) a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
                 t3 t4 t5 t6) F (wz GUNA_X) fc None m (seg_rom asegs))) cf ->
  g_size g <> 0 -> gz_used g <= gz_used g0 -> uA_from g -> - POS_MAX < x_pos (g_x g) -> frm0 fc ->
  implMA (un_k gops ch (g, 0)) st uA_Q cf.
Proof.
  intros crs lvs Σ' PM' mo' st m g j0 w8 w16 w24 xra t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
         t3 t4 t5 t6 F fc cf Hcrs Hlvs Hbud Hinv FR HM' HFD HA Hs Hused Hfrom Hp1 Hfc.
  pose proof uA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hinv as (Henv & _).
  pose proof Henv as (Henv0 & _).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite uA_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (uA_stkL m _ _ _ _ _ FR) as STKf.
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  unfold in_int in Hch.
  rewrite un_k_ok.
  destruct (Z.ltb_spec ch 0) as [Hneg|Hpos].
  - rewrite gret_mret.
    eapply (uA_exit_same crs lvs Σ' PM' mo' st m g F fc _ cf Hcrs Hlvs Hinv STKf HM' HA);
      [ intros ms <-; eapply gunA_wx_neg;
          first [exact FR | exact STK | exact MI | exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO
                | exact SPH | lia]
      | exact Hused | exact (proj1 Hfrom) | exact (proj2 Hfrom) | exact Hfc ].
  - eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
    { intros ms <-. eapply gunA_wx with (P := fun m' => m' = m);
        first [exact FR | exact STK | exact MI | reflexivity | exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS
              | exact LO | exact SPH | lia]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HK & HA1). clear HA1x.
    destruct HK as (xra' & t0' & t1' & t2' & x0' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & x4' & x5' & x6' & x7' &
                    x8' & x9' & x10' & x11' & t3' & t4' & t5' & m1 & j0' & j8' & j16' & j24' & j32' & j40' & j48' & j56' &
                    j72' & -> & FR1 & ST1 & -> & MU1 & WM1 & MI1).
    exact (uA_push crs lvs Σ' PM' mo' st m g j0' j8' j16' j24' j32' j40' j48' j56' j72' xra' t0' t1' t2' x0' a0' a1' a2'
             a3' a4' a5' a6' a7' x4' x5' x6' x7' x8' x9' x10' x11' t3' t4' t5' F fc c1 Hcrs Hlvs Hbud Hinv FR1 HM' HFD HA1
             Hs Hused Hfrom Hp1 ltac:(lia) Hfc).
Qed.

(** After stores inside the head ([(A, A + 136)]): the invariant for a handle [g'] that differs from [g] only in
    fields the head holds, given the new head cells (as the walks leave them) and [g']'s field facts. *)
Lemma uA_head_move : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g g' : G)
    nxt nxt' inp outp start skip skip' ni no ti to how eof past past' rst ao pad0 pad1 p1 p2,
  uA_inv crs lvs Σ' st m g -> stk asegs m (usp + -192) usp ->
  rw_cells asegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate asegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  A = addr (g_self g) -> (16 <= length pad0)%nat ->
  munch [(A, A + 136)] m m' -> wmono asegs m m' -> mem_inv asegs m' ->
  rw_cells asegs m' A
    (gunA_hd (x_have (g_x g')) nxt' (x_pos (g_x g')) GZ_READ (g_fd g') (addr (fst (g_path g'))) (g_size g') (g_want g')
             inp outp (g_direct g') (g_junk g') how (g_again g') start eof past' (g_level g') (g_strategy g') rst skip'
             (g_err g') (msg_addr addr g') (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1) ->
  gz_fields addr g' inp outp nxt' start skip' ni no how eof past' rst ao ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g -> g_strm g' = g_strm g ->
  g_size g' = g_size g -> g_mode g' = g_mode g -> g_direct g' = g_direct g -> g_msg g' = g_msg g ->
  gz_live g' = gz_live g -> g_fd g' = g_fd g -> owned (Some g') = owned (Some g) ->
  gz_ok g' -> gz_er (Some g') ->
  uA_inv crs lvs Σ' st m' g'.
Proof.
  intros crs lvs Σ' st m m' g g' nxt nxt' inp outp start skip skip' ni no ti to how eof past past' rst ao pad0 pad1 p1
         p2 Hinv STKf Hzs Hfields Hmem Hz Hdisj Hrng Hfile L16 MU WM MI GH' Hf' Eself Ein Eout Epath Estrm Esize Emode
         Edir Emsg Elive Efd Eo Hok' Her'.
  pose proof uA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  assert (Hm' : g_mode g' = GZ_READ) by (rewrite Emode; exact Hm).
  pose proof Hgf as [_ Hokg]. destruct (Hokg g eq_refl) as (_ & HA' & HA63).
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  eapply (uA_inv_write crs lvs Σ' st m m' g g' [(A, A + 136)] Hinv STKf MU).
  - intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
    change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
    pose proof (outside_mem _ _ _ _ (in_gzfp_self addr dblocks iblocks g) Hx) as X1.
    rewrite <- Hfile in X1. unfold GZ_STATE_SIZE in X1. split; [lia| exact I].
  - exact WM.
  - exact MI.
  - intros m'' MU' WM'. apply (ART_of_munch RT AF Σ' m m'' _ lo ART' LOW' MU' WM').
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right. right. left. exists A, 248.
    split; [exact INA| lia].
  - split; [split; [rewrite Eself; exact Hfile|]|].
    + assert (Kt : keeps asegs (GzKeepA.tail_K addr dblocks iblocks g') m m').
      { apply (disj_all_keeps asegs _ _ m m' MU WM). unfold disj_all, GzKeepA.tail_K. constructor.
        - cbn. rewrite Eself, <- Hfile. unfold GZ_OFF_STRM, GZ_STATE_SIZE. split; [lia| exact I].
        - apply Forall_forall. intros iv Hiv.
          assert (Hiv' : In iv (fp_of addr (gz_owned dblocks iblocks g))).
          { pose proof Eo as Eo'. unfold GzContracts.owned, gz_allocs in Eo'. injection Eo' as _ Eo'.
            rewrite <- Eo'. exact Hiv. }
          pose proof Hdisj as Hd. unfold gz_fp, gz_allocs, fp_of in Hd. cbn [map ivs_disjoint fst snd] in Hd.
          destruct Hd as [Hd _]. rewrite Forall_forall in Hd. specialize (Hd iv Hiv'). cbn.
          rewrite <- Hfile in Hd. unfold GZ_STATE_SIZE in Hd. split; [lia| exact I]. }
      assert (GH'' : rw_cells asegs m' (addr (g_self g))
                       (head_cells addr g' nxt' inp outp start skip' how eof past' rst pad0 pad1)).
      { unfold head_cells. rewrite <- Hfile. apply PGzlookA.glk_hd_toA; [exact Hm'| exact L16|].
        rewrite Hm'. unfold gunA_hd in GH'. unfold RLook.glk_hd. exact GH'. }
      rewrite Hfile in Hzs, Hz |- *.
      exact (gz_rel_move addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m m' g g' nxt' inp outp start
               skip' ni no ti to how eof past' rst ao pad0 pad1 p1 p2 Hzs Hmem Hz Hdisj Hrng
               (proj1 (pf_api_read g Her Hm g eq_refl)) Eself Ein Eout Epath Estrm Esize Emode Edir Elive
               (or_intror Emsg) Kt GH'' Hf').
    + intros g1 E. injection E as <-. split; [exact Hok'|]. split; [exact HA'| exact HA63].
  - exact Her'.
  - exact Hm'.
  - exact (sk_rd_same rd_eof g g' st Hrok Efd Emode).
  - exact Eo.
Qed.

(** The skip loop's register file at its head (the walks' [gunA_lr]). *)
Local Notation uLR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :=
  (mkR xra (wz (usp + -192)) gp tp t0 t1 t2 (wz ((A + 8) ≫ 3 + SHB)) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
       (wz ((A + 16) ≫ 3 + SHB)) (wz ((A + 144) ≫ 3 + SHB)) (wz (A + 112)) (wz (A + 8)) (wz (A + 16))
       (wz (A + 88)) (wz (A + 144)) (wz ((A + 112) ≫ 3 + SHB)) (wz (A ≫ 3 + SHB))
       (wz ((A + 88) ≫ 3 + SHB)) t3 t4 t5 t6).

(** From the exit state X with the handle [set_past 1 (set_skip14 0 g)] in the head (written from [g]'s at [m]): on
    to [un_k]. *)
Lemma uA_past_exit : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m m1 : mem) nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 (j0 : list byte)
    (w8 w16 w24 xra t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (c1 : config),
  crs <= cr_of FGzungetc -> (lvs <= lv_of FGzungetc)%nat ->
  uA_inv crs lvs Σ' st m g -> stk asegs m (usp + -192) usp ->
  rw_cells asegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate asegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  A = addr (g_self g) -> (16 <= length pad0)%nat ->
  munch [(A, A + 136)] m m1 -> wmono asegs m m1 -> mem_inv asegs m1 ->
  rw_cells asegs m1 A
    (gunA_hd 0 nxt (x_pos (g_x g)) GZ_READ (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g) inp outp (g_direct g)
             (g_junk g) how (g_again g) start eof 1 (g_level g) (g_strategy g) rst 0 (g_err g) (msg_addr addr g)
             (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1) ->
  rw_cells asegs m1 (usp + -192) (gunA_frL A ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ch j0 w8 w16 w24) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (mkR xra (wz (usp + -192)) gp tp t0 t1 t2 x0 (wz A) a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
                 t3 t4 t5 t6) F (wz GUNA_X) fc None m1 (seg_rom asegs))) c1 ->
  x_have (g_x g) = 0 -> g_size g <> 0 -> gz_used g <= gz_used g0 -> uA_from g -> - POS_MAX < x_pos (g_x g) ->
  frm0 fc ->
  implMA (un_k gops ch (set_past 1 (set_skip14 0 g), 0)) st uA_Q c1.
Proof.
  intros crs lvs Σ' PM' mo' g st m m1 nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 j0 w8 w16
         w24 xra t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 F fc c1 Hcrs Hlvs Hinv
         STKf Hzs Hfields Hmem Hz Hdisj Hrng Hfile L16 MU1 WM1 MI1 GH1 FR1 HM' HFD HA1 Eh0 Hs Hused Hfrom Hp1 Hfc.
  pose proof Hinv as (_ & _ & Hgf & Her & Hm & _).
  pose proof Hgf as [_ Hok]. destruct (Hok g eq_refl) as (Hgok & _ & _).
  pose proof Hgok as Hg'. gz_ok_parts Hg'.
  assert (Hinv1 : uA_inv crs lvs Σ' st m1 (set_past 1 (set_skip14 0 g))).
  { eapply (uA_head_move crs lvs Σ' st m m1 g (set_past 1 (set_skip14 0 g)) nxt nxt inp outp start skip 0 ni no ti to
              how eof past 1 rst ao pad0 pad1 p1 p2 Hinv STKf Hzs Hfields Hmem Hz Hdisj Hrng Hfile L16 MU1 WM1 MI1).
    - change (msg_addr addr (set_past 1 (set_skip14 0 g))) with (msg_addr addr g).
      cbn [set_past set_skip14 set_skip set_seek g_x g_fd g_path g_size g_want g_direct g_junk g_again g_level
           g_strategy g_err x_have x_pos].
      rewrite Eh0. exact GH1.
    - apply (sk_past_fields addr (set_skip14 0 g) inp outp nxt start 0 ni no how eof past rst ao); [| exact Hm].
      exact (sk_skip14_fields addr g 0 inp outp nxt start skip ni no how eof past rst ao Hfields).
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - apply sk_past_ok. apply sk_skip14_ok; [exact Hgok| lia].
    - apply sk_past_er. apply sk_skip14_er. exact Her. }
  eapply (uA_kexit crs lvs Σ' PM' mo' st m1 (set_past 1 (set_skip14 0 g)) j0 w8 w16 w24 xra t0 t1 t2 x0 a0 a1 a2 a3 a4 a5
            a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 F fc c1 Hcrs Hlvs _ Hinv1 FR1 HM' HFD HA1).
  - exact Hs.
  - unfold gz_used in Hused |- *. cbn [set_past set_skip14 set_skip set_seek g_x x_pos g_seek g_skip Z.eqb].
    destruct (g_seek g =? 0); lia.
  - exact Hfrom.
  - exact Hp1.
  - exact Hfc.
  Unshelve. intros N. exfalso. apply N. exact Eh0.
Qed.

(** "unexpected end of file" (0x23e60, PGzdecompA's GD_EMSG): a literal the runtime keeps addressable (its ACC_LITS
    row), with one 0 byte of rodata after its NUL up to the next 8-aligned address. *)
Lemma uA_elit : ro_litA RT GUNA_EMSG (zlen msg_unexpected_eof + 1).
Proof.
  assert (E : zlen msg_unexpected_eof + 1 = 23) by reflexivity. rewrite E.
  unfold ro_litA, GUNA_EMSG. split; [lia|]. split; [unfold SEGTOP_A; lia|].
  intros Σ0 m0 Hart0. pose proof (af_acc_lits RT AF Σ0 m0 Hart0) as H. rewrite Forall_forall in H.
  apply (H (0x23e40, 23)). unfold ACC_LITS. repeat (first [left; reflexivity | right]).
Qed.

Lemma uA_emsg_ro : ro_bytes asegs GUNA_EMSG (gz_bytes (msg_unexpected_eof ++ [0])).
Proof. unfold GUNA_EMSG. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma uA_emsg_slack : ro_bytes asegs (GUNA_EMSG + zlen msg_unexpected_eof + 1) (gz_bytes [0]).
Proof. unfold GUNA_EMSG. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma uA_emsg_cstr : forall m, mem_inv asegs m -> GzContracts.cstr asegs m GUNA_EMSG msg_unexpected_eof.
Proof.
  intros m Hmi. split.
  - unfold GUNA_EMSG. apply ro_bytes_at; [exact Hmi| lia| cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity.
  - unfold msg_unexpected_eof. repeat (apply Forall_cons; [lia|]). apply Forall_nil.
Qed.

(** The skip loop's head (L) with nothing pending at the end of the input (x.have = 0, eof set; avail_in is 0 by
    [gz_er]), any fuel: skip := 0, past := 1 and the exit; inside a gzip member with no error yet, gz_error(state,
    Z_BUF_ERROR, "unexpected end of file") first, by its contract (it keeps x.have). *)
Lemma uA_loop_eof : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (j0 : list byte) (w8 w16 w24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_error <= cr_of FGzungetc -> (lvs + lv_of FGz_error <= lv_of FGzungetc)%nat ->
  uA_inv crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -192) (gunA_frL A ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ch j0 w8 w16 w24) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (uLR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GUNA_L) fc None m (seg_rom asegs))) cf ->
  x_have (g_x g) = 0 -> g_eof g <> 0 -> g_size g <> 0 -> gz_used g <= gz_used g0 -> uA_from g ->
  - POS_MAX < x_pos (g_x g) -> frm0 fc ->
  implMA (gz_skip_loop gops gfuel n g) st (fun r s' cf' => implMA (un_k gops ch r) s' uA_Q cf') cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m j0 w8 w16 w24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf
         Hb1 Hb2 Hinv FR HM' HFD HA Eh0 He Hs Hused Hfrom Hp1 Hfc.
  destruct n as [|n].
  { cbn [gz_skip_loop]. rewrite gunr_munr. apply implMA_unr. }
  pose proof uA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hres as (Hfk1 & Hfk2 & Hfk3 & Hc0 & Hcf0 & Hc1 & Hc2 & Hl2).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite uA_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (uA_stkL m _ _ _ _ _ FR) as STKf.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (uA_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & L16 & Ehw & Eef & Eps
    & Esk).
  subst how eof.
  pose proof Hgf as [_ Hok]. destruct (Hok g eq_refl) as (_ & HA' & HA63).
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & Ok26).
  pose proof Ok18 as Ok18i. unfold in_int in Ok18i.
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (Heof1 : g_eof g = 1) by (destruct Heof as [E|E]; [exfalso; exact (He E)| exact E]).
  rewrite Eh0 in GH.
  pose proof Hzs as Hzs0. rewrite Eain in Hzs0. unfold GZ_OFF_STRM in Hzs0.
  (* no gz_error to raise: skip := 0, past := 1, the exit *)
  assert (GO : (g_how g <> GZIP \/ g_err g <> 0) ->
               implMA (gret gops g) st
                 (fun g' s' c' => implMA (un_k gops ch (set_past 1 (set_skip14 0 g'), 0)) s' uA_Q c') cf).
  { intros Hne. rewrite gret_mret.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
    { intros ms <-. eapply (gunA_wl_eof_go RT AF);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
              | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact Hzs0 | exact He | exact Hne | exact MI
              | (unfold LOOK, GZIP in Ehow; lia) | lia]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HK & HA1). clear HA1x.
    destruct HK as (xra' & t0' & t1' & t2' & x0' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & x2' & x3' & x4' & x5' &
                    x6' & x7' & x8' & x9' & x10' & x11' & t3' & t4' & t5' & t6' & m1 & j0' & w8' & w16' & w24' & -> & FR1 &
                    ST1 & (GH1 & _) & MU1 & WM1 & MI1).
    apply (implMA_retF nstep). cbv beta.
    exact (uA_past_exit crs lvs Σ' PM' mo' g st m m1 nxt inp outp start skip ni no ti to (g_how g) (g_eof g) past rst ao
             pad0 pad1 p1 p2 j0' w8' w16' w24' xra' t0' t1' t2' x0' a0' a1' a2' a3' a4' a5' a6' a7' x2' x3' x4' x5' x6' x7'
             x8' x9' x10' x11' t3' t4' t5' t6' F fc c1 ltac:(lia) ltac:(lia) Hinv STKf Hzs Hfields Hmem Hz Hdisj Hrng
             Hfile L16 MU1 WM1 MI1 GH1 FR1 HM' HFD HA1 Eh0 Hs Hused Hfrom Hp1 Hfc). }
  eapply skA_eof; try first [exact gret_mret | exact gbind_mbind | exact gunr_munr | exact Hnobs | exact Eh0 | exact He
                            | exact Eain].
  cbv beta.
  destruct (Z.eqb_spec (g_how g) GZIP) as [Ehg|Nhg]; cbn [andb]; [| exact (GO (or_introl Nhg))].
  destruct (Z.eqb_spec (g_err g) Z_OK) as [Ee0|Nee]; [| exact (GO (or_intror Nee))].
  clear GO.
  (* gz_error(state, Z_BUF_ERROR, "unexpected end of file"), which returns to PAST *)
  pose proof Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  destruct (F1 Hs) as (pi & Epi & Einp).
  destruct (F2 (conj Hs (or_introl Hm))) as (po' & Epo' & Eoutp).
  destruct (Hz1 Hs) as (iz & Ezi).
  pose proof Hmem as (_ & Hou & _ & Hpath & _).
  pose proof (PDecomp.pd_own_err_perm dblocks iblocks g Hs) as HOperm.
  assert (Hpin : In (fst (g_path g), zlen (snd (g_path g)) + 1) (PDecomp.pd_own_err dblocks iblocks g)).
  { unfold PDecomp.pd_own_err. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
  pose proof (PDecomp.pd_own_err_sep addr dblocks iblocks g Hs Hdisj) as HOdisj.
  assert (Hmr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs E. pose proof Hrng as R. rewrite Forall_forall in R.
    pose proof (R _ (in_gzfp_owned addr dblocks iblocks g _ (in_fp addr _ _ (in_owned_msg dblocks iblocks g p bs E))))
      as R1.
    cbn [fst snd] in R1. unfold zlen in R1. lia. }
  assert (Hlen9 : (length (PDecomp.pd_own_err dblocks iblocks g) <= 9)%nat).
  { unfold PDecomp.pd_own_err, buf_allocs, z_allocs. rewrite Epi, Epo', Ezi. cbn [app length].
    pose proof (Hiblen iz). lia. }
  assert (Hsrc : s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off)
    by (intros N; exfalso; exact (N Eain)).
  rewrite Ehg in GH. rewrite Ee0 in GH.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
  { intros ms <-. eapply (gunA_wl_eof_err RT AF);
      first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
            | exact INA | exact FR | exact GH | exact Hzs0 | exact He | exact MI | lia]. }
  intros c2 HA2x.
  destruct (ASTA_unpack RT Σ' _ _ c2 HA2x) as (ms2 & (a3' & a4' & a5' & a6' & a7' & ->) & HA2).
  clear HA2x.
  pose proof (ERRA g Z_BUF_ERROR (Some msg_unexpected_eof) GUNA_EMSG (PDecomp.pd_own_err dblocks iblocks g)
                nxt inp outp start skip (g_how g) (g_eof g) past rst pad0 pad1 ltac:(unfold in_int, Z_BUF_ERROR; lia) Ok18
                ltac:(rewrite <- Hfile; exact HA') ltac:(rewrite <- Hfile; exact HA63) Ok25 Hpin Hlen9 HOdisj Hmok Hmr)
    as EC.
  cbv zeta in EC. unfold call_contract_A in EC. rewrite <- Hfile in EC. rewrite Hpce in EC.
  eapply implMA_mono.
  { eapply EC.
    - assert (LB1 : (length (rt_live RT Σ') <= length (cl_live c)
                       + length ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ PDecomp.pd_own_err dblocks iblocks g))%nat)
        by (rewrite <- (Permutation_length HOperm); exact Hbd).
      exact (conj (Lperm _ _ _ _ _ _ _ _ HOperm Henv0) (conj Htp (conj (Permutation_Forall HOperm Hlive)
               (conj Hcl (conj Hcf LB1))))).
    - cbv beta iota. split; [exact Hhead|]. split; [exact (conj (proj1 Hpath) Ok24)|].
      split; [reflexivity|]. split; [rewrite gzw_wz; reflexivity|].
      split; [exact (uA_emsg_cstr m MI)|]. split; [exact uA_emsg_ro|].
      split; [vm_compute; intros Hc0'; discriminate Hc0'|]. split; [reflexivity|].
      split; [unfold GUNA_EMSG; lia|].
      split; [change (zlen msg_unexpected_eof) with 22; unfold GUNA_EMSG, SEGTOP_A; lia|].
      split; [intros _; exact uA_elit|].
      intros _. exists (gz_bytes [0]). split; [exact uA_emsg_slack|].
      split; vm_compute; intros Hc0'; discriminate Hc0'.
    - constructor.
    - rewrite uA_sp'. pose proof Hstk as (_ & _ & _ & Hs4). lia.
    - rewrite uA_sp'. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PM' mo' HFD).
    - exact (pin_mat_stable PM' mo' HM').
    - exact ART'.
    - unfold call_ok. rewrite uA_sp'. split; [exact STK|]. split; [exact LOW'|]. split; [ul|]. split; [ul|].
      clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite uA_sp', (rt_ceil_vsh RT Σ Σ' VS0). lia.
    - rewrite FRS. lia.
    - lia.
    - lia.
    - exact HA2. }
  { intros g2 st2 cf2 (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2). cbv beta in LK2.
    destruct (ASTA_unpack RT Σ2 _ _ cf2 HC) as (ms2' & (Hpost & Haft) & HC'). clear HC.
    unfold gz_post in Hpost.
    destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fcc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
    destruct Hres2 as (Herr' & Hmo' & _ & GH2 & Hmsg2).
    cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite uA_sp' in STK2.
    rewrite ret_pc_even in HC' by (unfold GUNA_PAST; lia).
    cbv beta.
    destruct Herr' as (h & e' & mg & -> & He' & Hh').
    change (set_msg mg (set_err e' (set_have h g))) with (PDecomp.pd_ge g h e' mg) in *.
    assert (Eh : h = 0) by (destruct Hh' as [E|E]; [exact E| rewrite E; exact Eh0]).
    (* what gz_error kept *)
    assert (KA : In (A + GZ_OFF_STRM, A + GZ_STATE_SIZE)
                    ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr (PDecomp.pd_own_err dblocks iblocks g)))
      by (left; reflexivity).
    assert (KPe : keeps asegs (PDecomp.pd_kept addr dblocks iblocks g) m m2).
    { eapply keeps_sub; [exact Hk2|]. apply not_outside_sub. constructor.
      + exists (A + GZ_OFF_STRM, A + GZ_STATE_SIZE). split; [left; reflexivity|].
        cbn [fst snd]. rewrite <- Hfile. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
      + apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
        unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn). right. apply in_fp.
        unfold PDecomp.pd_own_err. apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn]; [apply in_or_app; left; exact Hpn|].
        apply in_or_app. right. apply in_or_app. right. exact Hpn. }
    assert (Hout_e : In (po', zlen (b_data (g_out g))) (PDecomp.pd_own_err dblocks iblocks g)).
    { unfold PDecomp.pd_own_err, buf_allocs. rewrite Epo'. apply in_or_app. right. apply in_or_app. left. left.
      reflexivity. }
    pose proof (in_fp addr _ _ Hout_e) as Hoi. cbn [fst snd] in Hoi.
    assert (U2 : u8arr asegs m2 outp (gz_bytes (b_data (g_out g)))).
    { specialize (Hou (conj Hs (or_introl Hm))).
      apply (GzCall.u8arr_agree asegs m m2 _ _ Hou).
      eapply keeps_agree_iv; [exact Hk2| right; exact Hoi| lia|].
      unfold gz_bytes, zlen. rewrite length_map. lia. }
    assert (ZP2 : rw_cells asegs m2 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
    { rewrite <- Hfile. eapply PGzavailA.gav_keeps_cells; [exact Hzs| exact Hk2| exact KA| lia|].
      rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
    rewrite Hfile in Hz.
    pose proof (PDecomp.pd_ge_perm dblocks iblocks g h e' mg Hs) as P2.
    pose proof Henv2 as (Henv2a & Htp2 & Hlive2 & Hcl2 & Hcf2 & Hbd2).
    assert (Henv3 : envA Σ2 c st2 m2 (owned (Some (PDecomp.pd_ge g h e' mg))) (wz (usp + -192)) tp lo).
    { assert (LB2 : (length (rt_live RT Σ2) <= length (cl_live c)
                       + length (owned (Some (PDecomp.pd_ge g h e' mg))))%nat)
        by (rewrite <- (Permutation_length P2); exact Hbd2).
      exact (conj (Lperm _ _ _ _ _ _ _ _ P2 Henv2a) (conj Htp2 (conj (Permutation_Forall P2 Hlive2)
               (conj Hcl2 (conj Hcf2 LB2))))). }
    pose proof (Lmono c st st2 m m2 sp (wz (usp + -192)) [] ERRNO_IV Hfr2 ltac:(rewrite uA_sp'; lia) (fun _ _ => I)) as Fr2.
    assert (FR2 : rw_cells asegs m2 (usp + -192)
                    (gunA_frL A ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ch j0 w8 w16 w24)).
    { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq.
      apply (Labove c st st2 m m2 (wz (usp + -192)) [] yq Hfr2); [rewrite uA_sp'; lia| exact I]. }
    assert (Hrel2 : gz_rel asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m2 (addr (g_self g))
                      (PDecomp.pd_ge g h e' mg)).
    { refine (PGzdecompA.gdA_ge_rel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m m2 g h e' mg nxt
                inp outp start skip ni no ti to (g_how g) (g_eof g) past rst ao pad0 pad1 p1 p2 Hh' Hfields Hmem Hz Hdisj
                Hrng ZP2 Hm Hs Hsrc KPe U2 _ _).
      - rewrite <- Hfile. exact GH2.
      - intros p bs Em. rewrite <- Hfile. exact (Hmsg2 p bs Em). }
    assert (Hgf2 : gzh st2 m2 A (Some (PDecomp.pd_ge g h e' mg))).
    { split; [split; [exact Hfile| rewrite Hfile; exact Hrel2]|]. intros g1 E. injection E as <-.
      split; [| split; [exact HA'| exact HA63]].
      apply PDecomp.pd_ge_ok; [exact Hgok| exact Hh'|].
      destruct He' as [-> | ->]; unfold in_int, Z_BUF_ERROR, Z_MEM_ERROR; lia. }
    assert (Her2 : gz_er (Some (PDecomp.pd_ge g h e' mg))).
    { intros g1 E Hm1. injection E as <-.
      exact (PDecomp.pd_ge_er g h e' mg (Her g eq_refl) Hm He' (fun _ => conj Heof1 Ehg) Hh' Hmo' Hm1). }
    assert (Hrok2 : rd_ok rd_eof (Some (PDecomp.pd_ge g h e' mg)) st2).
    { intros g1 E _. injection E as <-. exact (rd_frame _ _ _ _ _ _ _ _ Hfr2 (Hrok g eq_refl Hm)). }
    assert (Hinv2 : uA_inv (crs + cr_of FGz_error) (lvs + lv_of FGz_error) Σ2 st2 m2 (PDecomp.pd_ge g h e' mg)).
    { refine (conj Henv3 (conj (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2) (conj Hgf2 (conj Her2 (conj Hm (conj Hrok2
                (conj ART2 (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))))).
      - rewrite FRS2. exact FRS.
      - rewrite SP2. exact SP0.
      - rewrite VS2. exact VS0.
      - lia.
      - lia.
      - exact (live_keep_trans _ _ _ _ _ _ _ LK
                 (live_keep_perm_r _ _ _ _ _ _ P2 (live_keep_perm_l _ _ _ _ _ _ HOperm LK2))). }
    subst h.
    destruct (uA_rel st2 m2 (PDecomp.pd_ge g 0 e' mg) Hgf2 Hm) as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 &
      ti2 & to2 & how2 & eof2 & past2 & rst2 & ao2 & pad02 & pad12 & p12 & p22 & GHb & _ & Hzsb & Hfieldsb & Hmemb &
      Hzb & Hdisjb & Hrngb & Hfileb & Hgokb & L16b & _ & _ & _ & _).
    change (x_have (g_x (PDecomp.pd_ge g 0 e' mg))) with 0 in GHb.
    pose proof (uA_stkL m2 _ _ _ _ _ FR2) as STKf2.
    pose proof Henv3 as (_ & _ & Hlive3 & _).
    assert (INA2 : In (A, 248) (rt_live RT Σ2)).
    { rewrite Hfile. inversion Hlive3 as [|? ? H _]. exact H. }
    (* PAST: skip := 0, past := 1, the exit *)
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true
              (asta_pin RT Σ2 _ _ cf2 HC')).
    { intros ms <-. eapply (gunA_wpast RT AF);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART2
              | (rewrite SP2; exact LOW') | exact INA2 | exact FR2 | exact STK2 | exact GHb | exact MI2 | lia]. }
    intros c3 HA3x.
    destruct (ASTA_unpack RT Σ2 _ _ c3 HA3x) as (ms3 & HK & HA3). clear HA3x.
    destruct HK as (xra' & t0' & t1' & t2' & x0' & a0' & a1' & a2' & a3'' & a4'' & a5'' & a6'' & a7'' & x2' & x3' & x4' &
                    x5' & x6' & x7' & x8' & x9' & x10' & x11' & t3' & t4' & t5' & t6' & m3 & j0' & w8' & w16' & w24' & -> &
                    FR3 & ST3 & GH3 & MU3 & WM3 & MI3).
    exact (uA_past_exit (crs + cr_of FGz_error) (lvs + lv_of FGz_error)%nat Σ2 (fun _ => True) (cfg_model cf2)
             (PDecomp.pd_ge g 0 e' mg) st2 m2 m3 nxt2 inp2 outp2 start2 skip2 ni2 no2 ti2 to2 how2 eof2 past2 rst2 ao2
             pad02 pad12 p12 p22 j0' w8' w16' w24' xra' t0' t1' t2' x0' a0' a1' a2' a3'' a4'' a5'' a6'' a7'' x2' x3' x4' x5'
             x6' x7' x8' x9' x10' x11' t3' t4' t5' t6' FF2 fcc2 c3 Hb1 Hb2 Hinv2 STKf2 Hzsb Hfieldsb Hmemb Hzb Hdisjb
             Hrngb Hfileb L16b MU3 WM3 MI3 GH3 FR3 mat_stable_true fdfs_only_true HA3 eq_refl Hs Hused Hfrom Hp1 Hfc2). }
Qed.

(** The skip loop's head (L) with nothing in out (x.have = 0) and a skip pending, any fuel: the end of the input
    ([uA_loop_eof]), or gz_fetch by its contract (once: on the empty file it produces nothing, and its 0 comes with
    eof set), then -1, or L again at the end of the input. *)
Lemma uA_loop0 : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (j0 : list byte) (w8 w16 w24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGzungetc ->
  (lvs + lv_of FGz_fetch + lv_of FGz_error <= lv_of FGzungetc)%nat ->
  uA_inv crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -192) (gunA_frL A ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ch j0 w8 w16 w24) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (uLR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GUNA_L) fc None m (seg_rom asegs))) cf ->
  x_have (g_x g) = 0 -> g_skip g <> 0 -> g_size g <> 0 -> gz_used g <= gz_used g0 -> uA_from g ->
  - POS_MAX < x_pos (g_x g) -> frm0 fc ->
  implMA (gz_skip_loop gops gfuel n g) st (fun r s' cf' => implMA (un_k gops ch r) s' uA_Q cf') cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m j0 w8 w16 w24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf
         Hb1 Hb2 Hinv FR HM' HFD HA Eh0 Hsk Hs Hused Hfrom Hp1 Hfc.
  pose proof Hres as (Hfk1 & Hfk2 & Hfk3 & Hc0 & Hcf0 & Hc1 & Hc2 & Hl2).
  destruct (Z.eq_dec (g_eof g) 0) as [He0|He].
  2: { exact (uA_loop_eof n crs lvs Σ' PM' mo' g st m j0 w8 w16 w24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
                cf ltac:(lia) ltac:(lia) Hinv FR HM' HFD HA Eh0 He Hs Hused Hfrom Hp1 Hfc). }
  destruct n as [|n].
  { cbn [gz_skip_loop]. rewrite gunr_munr. apply implMA_unr. }
  pose proof uA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite uA_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (uA_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & _ & _ & _ & _ & _ & _ & _ & Hfile & _ & _ & Ehw & Eef & _ & _).
  subst how eof.
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  rewrite Eh0, He0 in GH.
  eapply skA_fetch; try first [exact gret_mret | exact gbind_mbind | exact gunr_munr | exact Hnobs | exact Eh0
                              | (left; exact He0)].
  (* to gz_fetch's call *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
  { intros ms <-. eapply (gunA_wl_tofetch RT AF) with (c := ch) (j0 := j0) (w8 := w8) (w16 := w16) (w24 := w24);
      first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
            | exact INA | exact GH | exact MI | lia | lazymatch goal with |- ?G => fail 9 "GOAL" G end]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & (a1' & a2' & a3' & a4' & a5' & a6' & a7' & ->) & HA1).
  clear HA1x.
  pose proof (FETCHAE g A Eh0) as FC. unfold call_contract_A in FC. rewrite Hpcf in FC.
  eapply implMA_mono.
  { eapply FC.
    - exact Henv.
    - cbv beta. split; [split; [split; [exact Hgf| reflexivity]|]; split; [exact Hm|]; split; [exact Her| exact Hrok]|].
      exact (uA_eca _ _ _ _ _ _ (proj1 Henv)).
    - constructor.
    - rewrite uA_sp'. pose proof Hstk as (_ & _ & Hs3 & _). lia.
    - rewrite uA_sp'. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PM' mo' HFD).
    - exact (pin_mat_stable PM' mo' HM').
    - exact ART'.
    - unfold call_ok. rewrite uA_sp'. split; [exact STK|]. split; [exact LOW'|]. split; [ul|]. split; [ul|].
      clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite uA_sp', (rt_ceil_vsh RT Σ Σ' VS0). lia.
    - rewrite FRS. lia.
    - lia.
    - lia.
    - exact HA1. }
  intros [g1 r1] st2 cf2 (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2). cbv beta. cbn [fst snd] in LK2 |- *.
  destruct (ASTA_unpack RT Σ2 _ _ cf2 HC) as (ms2 & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as [[(Ee0 & Hr & Hm1 & Hgf2 & Her1 & Hrok1) [Hpos1 Hlr1]] [Heofr _]].
  cbn [fst snd] in Ee0, Hr, Hm1, Hgf2, Her1, Hrok1, Hpos1, Hlr1, Heofr, Henv2.
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite uA_sp' in STK2.
  rewrite ret_pc_even in HC' by (unfold GUNA_RF; lia).
  rewrite gzw_wz in Ee0. subst e0.
  assert (FR2 : rw_cells asegs m2 (usp + -192)
                  (gunA_frL A ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ch j0 w8 w16 w24)).
  { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c st st2 m m2 (wz (usp + -192)) ERRNO_IV yq Hfr2); [rewrite uA_sp'; lia| apply uA_out_errno; lia]. }
  pose proof (uA_stkL m2 _ _ _ _ _ FR2) as STKf2.
  assert (Hinv2 : uA_inv (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch) Σ2 st2 m2 g1).
  { refine (conj Henv2 (conj (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st2 m m2 sp (wz (usp + -192)) ERRNO_IV ERRNO_IV Hfr2
                                                               ltac:(rewrite uA_sp'; lia) (fun x H => H)))
             (conj Hgf2 (conj Her1 (conj Hm1 (conj Hrok1 (conj ART2 (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))))).
    - rewrite FRS2. exact FRS.
    - rewrite SP2. exact SP0.
    - rewrite VS2. exact VS0.
    - lia.
    - lia.
    - exact (live_keep_trans _ _ _ _ _ _ _ LK LK2). }
  pose proof Hpos1 as (P1 & P2 & P3 & P4 & P5).
  destruct (uA_rel st2 m2 g1 Hgf2 Hm1) as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 &
    past2 & rst2 & ao2 & pad02 & pad12 & p12 & p22 & GHb & _ & _ & _ & _ & _ & _ & _ & Hfileb & Hgokb & _ & _ & _ & _
    & Eskb).
  subst skip2.
  rewrite P4, Eh0 in GHb.
  pose proof Henv2 as (_ & _ & Hlive2 & _).
  assert (INA2 : In (A, 248) (rt_live RT Σ2)).
  { rewrite Hfileb. inversion Hlive2 as [|? ? H _]. exact H. }
  pose proof Hgokb as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hskr & _).
  destruct Hr as [Er|Er]; subst r1.
  - (* 0: L again, now at the end of the input *)
    replace ((0 =? -1) && (x_have (g_x g1) =? 0)) with false by reflexivity.
    replace (g_skip g1 =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite P3; exact Hsk).
    cbv iota.
    assert (Eh1 : x_have (g_x g1) = 0) by (rewrite P4; exact Eh0).
    assert (Heof1 : g_eof g1 <> 0) by (rewrite (Heofr eq_refl); lia).
    assert (Hused1 : gz_used g1 <= gz_used g0) by (rewrite (same_pos_used g g1 Hpos1); exact Hused).
    assert (Hfrom1 : uA_from g1) by (split; [rewrite P5; exact (proj1 Hfrom)| rewrite P1; exact (proj2 Hfrom)]).
    assert (Hp11 : - POS_MAX < x_pos (g_x g1)) by (rewrite P1; exact Hp1).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true
              (asta_pin RT Σ2 _ _ cf2 HC')).
    { intros ms <-. eapply (gunA_wfetch_more RT AF) with (P := fun m' => m' = m2);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART2
              | exact INA2 | exact FR2 | exact STK2 | exact GHb | reflexivity | exact MI2
              | (intros [N _]; discriminate N) | lia]. }
    intros c3 HA3x.
    destruct (ASTA_unpack RT Σ2 _ _ c3 HA3x) as (ms3 & HL & HA3). clear HA3x.
    destruct HL as (xra3 & t03 & t13 & t23 & a03 & a13 & a23 & a33 & a43 & a53 & a63 & a73 & t33 & t43 & t53 & t63 & m3 &
                    j3 & w83 & w163 & w243 & -> & FR3 & ST3 & -> & MU3 & WM3 & MI3).
    exact (uA_loop_eof n (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch)%nat Σ2 (fun _ => True) (cfg_model cf2) g1 st2 m2
             j3 w83 w163 w243 xra3 t03 t13 t23 a03 a13 a23 a33 a43 a53 a63 a73 t33 t43 t53 t63 FF2 fc2 c3
             ltac:(lia) ltac:(lia) Hinv2 FR3 mat_stable_true fdfs_only_true HA3 Eh1 Heof1 (proj1 Hlr1 eq_refl) Hused1
             Hfrom1 Hp11 Hfc2).
  - (* -1 with nothing pending: out *)
    replace ((-1 =? -1) && (x_have (g_x g1) =? 0)) with true by (rewrite P4, Eh0; reflexivity).
    cbv iota. rewrite un_k_err. rewrite gret_mret.
    eapply (uA_exit_same (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch)%nat Σ2 (fun _ => True) (cfg_model cf2) st2 m2 g1
              FF2 fc2 _ cf2 ltac:(lia) ltac:(lia) Hinv2 STKf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HC')).
    + intros ms <-. eapply (gunA_wfetch_fail RT AF);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART2
              | exact INA2 | exact FR2 | exact STK2 | exact GHb | exact MI2 | lia].
    + rewrite (same_pos_used g g1 Hpos1). exact Hused.
    + rewrite P5. exact (proj1 Hfrom).
    + rewrite P1. exact (proj2 Hfrom).
    + exact Hfc2.
Qed.

(** gz_skip's loop from L with a skip pending, any fuel: bytes in out are skipped (then the exit, or L again with
    nothing in out: [uA_loop0]); nothing in out: [uA_loop0]. *)
Lemma uA_loop : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (j0 : list byte) (w8 w16 w24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGzungetc ->
  (lvs + lv_of FGz_fetch + lv_of FGz_error <= lv_of FGzungetc)%nat ->
  uA_inv crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -192) (gunA_frL A ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ch j0 w8 w16 w24) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (uLR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GUNA_L) fc None m (seg_rom asegs))) cf ->
  g_skip g <> 0 -> g_size g <> 0 -> gz_used g <= gz_used g0 -> uA_from g ->
  - POS_MAX < x_pos (g_x g) -> frm0 fc ->
  implMA (gz_skip_loop gops gfuel n g) st (fun r s' cf' => implMA (un_k gops ch r) s' uA_Q cf') cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m j0 w8 w16 w24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf
         Hb1 Hb2 Hinv FR HM' HFD HA Hsk Hs Hused Hfrom Hp1 Hfc.
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Eh0|Nh0].
  { exact (uA_loop0 n crs lvs Σ' PM' mo' g st m j0 w8 w16 w24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf
             Hb1 Hb2 Hinv FR HM' HFD HA Eh0 Hsk Hs Hused Hfrom Hp1 Hfc). }
  destruct n as [|n].
  { cbn [gz_skip_loop]. rewrite gunr_munr. apply implMA_unr. }
  pose proof uA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hres as (Hfk1 & Hfk2 & Hfk3 & Hc0 & Hcf0 & Hc1 & Hc2 & Hl2).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite uA_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (uA_stkL m _ _ _ _ _ FR) as STKf.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (uA_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & L16 & Ehw & Eef & Eps
    & Esk).
  subst how eof skip.
  pose proof Hgok as (Ok1 & _ & Ok3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16 & _).
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (Hh0 : 0 <= x_have (g_x g)) by lia. assert (Hs0 : 0 <= g_skip g) by lia.
  assert (Hbud : forall g' : G, x_have (g_x g') <> 0 ->
            crs + cr_of FGz_error <= cr_of FGzungetc /\ (lvs + lv_of FGz_error <= lv_of FGzungetc)%nat)
    by (intros g' _; split; lia).
  destruct (sk_k_range g Nh0 Hsk Hh0 Hs0) as [Hk1 Hk2].
  pose proof (gz_used_ok g Hgok) as Eu.
  assert (Hok' : gz_ok (gz_skip_have g))
    by (apply sk_have_ok; [exact Hgok| exact Her| exact Hm| exact Nh0| exact Hsk| lia]).
  assert (Her' : gz_er (Some (gz_skip_have g)))
    by (apply sk_have_er; [exact Her| exact Hm| exact Nh0| exact Hsk| exact Hh0| exact Hs0]).
  assert (Hf' : gz_fields addr (gz_skip_have g) inp outp (nxt + sk_k g) start (g_skip g - sk_k g) ni no (g_how g)
                  (g_eof g) past rst ao)
    by exact (sk_have_fields addr g inp outp nxt start (g_skip g) ni no (g_how g) (g_eof g) past rst ao Hfields Hm Nh0
                Hsk Hh0 Hs0).
  assert (Hfrom' : uA_from (gz_skip_have g))
    by (split; [exact (proj1 Hfrom)| change (x_pos (g_x g0) <= x_pos (g_x g) + sk_k g); pose proof (proj2 Hfrom); lia]).
  assert (Hp1' : - POS_MAX < x_pos (g_x (gz_skip_have g))) by (change (- POS_MAX < x_pos (g_x g) + sk_k g); lia).
  assert (Hused' : gz_used (gz_skip_have g) <= gz_used g0)
    by (rewrite (sk_have_used g Hgok Nh0 Hsk); exact Hused).
  (* the invariant for gz_skip_have's handle, from the head the walks leave after a step over [k] bytes *)
  assert (HMV : forall (m1 : mem) k hv' sk', sk_k g = k -> x_have (g_x g) - k = hv' -> g_skip g - k = sk' ->
            munch [(A, A + 136)] m m1 -> wmono asegs m m1 -> mem_inv asegs m1 ->
            rw_cells asegs m1 A
              (gunA_hd hv' (nxt + k) (x_pos (g_x g) + k) GZ_READ (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g)
                 inp outp (g_direct g) (g_junk g) (g_how g) (g_again g) start (g_eof g) past (g_level g) (g_strategy g)
                 rst sk' (g_err g) (msg_addr addr g) (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1) ->
            uA_inv crs lvs Σ' st m1 (gz_skip_have g)).
  { intros m1 k hv' sk' Ek Ehv Esk' MU1 WM1 MI1 GH1. subst k hv' sk'.
    eapply (uA_head_move crs lvs Σ' st m m1 g (gz_skip_have g) nxt (nxt + sk_k g) inp outp start (g_skip g)
              (g_skip g - sk_k g) ni no ti to (g_how g) (g_eof g) past past rst ao pad0 pad1 p1 p2 Hinv STKf Hzs Hfields
              Hmem Hz Hdisj Hrng Hfile L16 MU1 WM1 MI1);
      [exact GH1| exact Hf'| reflexivity ..| exact Hok'| exact Her']. }
  eapply skA_have; try first [exact gret_mret | exact gbind_mbind | exact gunr_munr | exact Hnobs | exact Nh0].
  - (* nothing left to skip: the exit *)
    intros E0. change (g_skip g - sk_k g = 0) in E0. cbv beta.
    destruct (Z_lt_le_dec (g_skip g) (x_have (g_x g))) as [Hlt|Hge].
    + eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
      { intros ms <-. eapply (gunA_wl_part RT AF);
          first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
                | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact MI | lia]. }
      intros c1 HA1x.
      destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HK & HA1). clear HA1x.
      destruct HK as (xra' & t0' & t1' & t2' & x0' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & x2' & x3' & x4' &
                      x5' & x6' & x7' & x8' & x9' & x10' & x11' & t3' & t4' & t5' & t6' & m1 & j0' & w8' & w16' & w24' & -> &
                      FR1 & ST1 & GH1 & MU1 & WM1 & MI1).
      pose proof (HMV m1 (g_skip g) (x_have (g_x g) - g_skip g) 0 ltac:(lia) eq_refl ltac:(lia) MU1 WM1 MI1 GH1) as Hinv1.
      exact (uA_kexit crs lvs Σ' PM' mo' st m1 (gz_skip_have g) j0' w8' w16' w24' xra' t0' t1' t2' x0' a0' a1' a2' a3' a4'
               a5' a6' a7' x2' x3' x4' x5' x6' x7' x8' x9' x10' x11' t3' t4' t5' t6' F fc c1 ltac:(lia) ltac:(lia)
               (Hbud _) Hinv1 FR1 HM' HFD HA1 Hs Hused' Hfrom' Hp1' Hfc).
    + assert (Eeq : g_skip g = x_have (g_x g)) by lia.
      rewrite Eeq in GH.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
      { intros ms <-. eapply (gunA_wl_done RT AF);
          first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
                | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact MI | lia]. }
      intros c1 HA1x.
      destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HK & HA1). clear HA1x.
      destruct HK as (xra' & t0' & t1' & t2' & x0' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & x2' & x3' & x4' &
                      x5' & x6' & x7' & x8' & x9' & x10' & x11' & t3' & t4' & t5' & t6' & m1 & j0' & w8' & w16' & w24' & -> &
                      FR1 & ST1 & GH1 & MU1 & WM1 & MI1).
      pose proof (HMV m1 (x_have (g_x g)) 0 0 ltac:(lia) ltac:(lia) ltac:(lia) MU1 WM1 MI1 GH1) as Hinv1.
      exact (uA_kexit crs lvs Σ' PM' mo' st m1 (gz_skip_have g) j0' w8' w16' w24' xra' t0' t1' t2' x0' a0' a1' a2' a3' a4'
               a5' a6' a7' x2' x3' x4' x5' x6' x7' x8' x9' x10' x11' t3' t4' t5' t6' F fc c1 ltac:(lia) ltac:(lia)
               (Hbud _) Hinv1 FR1 HM' HFD HA1 Hs Hused' Hfrom' Hp1' Hfc).
  - (* some left: all of out skipped, L again with nothing in out *)
    intros N0.
    assert (Ek : sk_k g = x_have (g_x g)).
    { change (g_skip g - sk_k g <> 0) in N0. unfold sk_k in *.
      destruct (Z.gtb_spec (x_have (g_x g)) (g_skip g)); lia. }
    assert (Hlt : x_have (g_x g) < g_skip g) by (change (g_skip g - sk_k g <> 0) in N0; lia).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
    { intros ms <-. eapply (gunA_wl_more RT AF);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
              | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact MI | lia]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HL & HA1). clear HA1x.
    destruct HL as (xra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
                    j0' & w8' & w16' & w24' & -> & FR1 & ST1 & GH1 & MU1 & WM1 & MI1).
    pose proof (HMV m1 (x_have (g_x g)) 0 (g_skip g - x_have (g_x g)) Ek ltac:(lia) eq_refl MU1 WM1 MI1 GH1) as Hinv1.
    exact (uA_loop0 n crs lvs Σ' PM' mo' (gz_skip_have g) st m1 j0' w8' w16' w24' xra' t0' t1' t2' a0' a1' a2' a3' a4' a5'
             a6' a7' t3' t4' t5' t6' F fc c1 Hb1 Hb2 Hinv1 FR1 HM' HFD HA1
             ltac:(change (x_have (g_x g) - sk_k g = 0); lia) N0 Hs Hused' Hfrom' Hp1' Hfc).
Qed.

(** Writes inside gzungetc's own frame only: the invariant at the new memory (what the handle owns is below it). *)
Lemma uA_inv_frame : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g : G),
  uA_inv crs lvs Σ' st m g -> stk asegs m (usp + -192) usp -> munch [(usp - 192, usp)] m m' -> wmono asegs m m' ->
  mem_inv asegs m' -> uA_inv crs lvs Σ' st m' g.
Proof.
  intros crs lvs Σ' st m m' g Hinv STKf MU WM MI.
  pose proof uA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hinv as (Henv & _ & Hgf & Her & Hm & Hrok & ART' & _ & SP0 & _).
  pose proof Henv as (Henv0 & _).
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as Hbelow.
  assert (KEEP : keeps asegs (fp_of addr (owned (Some g))) m m').
  { apply (disj_all_keeps asegs _ _ m m' MU WM). unfold disj_all. refine (Forall_impl _ _ Hbelow).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  eapply (uA_inv_write crs lvs Σ' st m m' g g [(usp - 192, usp)] Hinv STKf MU);
    [| exact WM| exact MI| | | exact Her| exact Hm| exact Hrok| reflexivity].
  - intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _]. split; [lia| exact I].
  - intros m'' MU' WM'. apply (ART_of_munch RT AF Σ' m m'' _ lo ART' LOW' MU' WM').
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP in *. lia.
  - exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st st m m' _ g Hgf
             (proj1 (pf_api_read g Her Hm g eq_refl)) KEEP).
Qed.

(** The return with -1 after a stretch that wrote inside gzungetc's own frame only. *)
Lemma uA_exit_fr : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem)
    (g : G) (F : bvmap 5 word) (fc : bv 32) (Pm : machine_state -> Prop) (cf : config),
  crs <= cr_of FGzungetc -> (lvs <= lv_of FGzungetc)%nat ->
  uA_inv crs lvs Σ' st m g -> stk asegs m (usp + -192) usp -> mat_stable PM' -> ASTA RT Σ' (pin PM' mo') Pm cf ->
  (forall ms, Pm ms -> evt asegs (gunA_ret lo usp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp F fc (-1)
                                    [(usp - 192, usp)] (fun _ => True) m) ms) ->
  gz_used g <= gz_used g0 -> g_fd g = g_fd g0 -> x_pos (g_x g0) <= x_pos (g_x g) -> frm0 fc ->
  implMA (mret (Some g, -1)) st uA_Q cf.
Proof.
  intros crs lvs Σ' PM' mo' st m g F fc Pm cf Hcrs Hlvs Hinv STKf HM' HA Hw Hused Hfd' Hxp' Hfc.
  pose proof Hinv as (Henv & _ & Hgf & Her & Hm & Hrok & ART' & _ & SP0 & _).
  pose proof Henv as (Henv0 & _).
  pose proof uA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as Hbelow.
  eapply (uA_exit crs lvs Σ' PM' mo' st m g g (-1) [(usp - 192, usp)] (fun _ => True) F fc Pm cf Hcrs Hlvs Hinv STKf HM'
            HA Hw);
    [| | | exact Her| exact Hm| exact Hrok| reflexivity| exact Hused| exact Hfd'| lia| lia| exact Hfc].
  - intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _]. split; [lia| exact I].
  - intros m' MU' WM'. apply (ART_of_munch RT AF Σ' m m' _ lo ART' LOW' MU' WM').
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP in *. lia.
  - intros m' _ MU' WM' _.
    assert (KEEP : keeps asegs (fp_of addr (owned (Some g))) m m').
    { apply (disj_all_keeps asegs _ _ m m' MU' WM'). unfold disj_all. refine (Forall_impl _ _ Hbelow).
      intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
    exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st st m m' _ g Hgf
             (proj1 (pf_api_read g Her Hm g eq_refl)) KEEP).
Qed.

(** From the skip test (SK): no skip pending (c < 0 gives -1, else the push), or gz_skip's loop. *)
Lemma uA_sk : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem) (g : G)
    (j0 j8 j16 j24 j32 j40 j48 j56 j72 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGzungetc ->
  (lvs + lv_of FGz_fetch + lv_of FGz_error <= lv_of FGzungetc)%nat ->
  uA_inv crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -192)
    (gunA_frS A ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j16 j24 j32 j40 j48 j56 j72) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (mkR xra (wz (usp + -192)) gp tp t0 t1 t2 (wz ch) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
                 (wz SHB) (wz (A ≫ 3)) s4 (wz (A + 72)) (wz ((A + 72) ≫ 3 + SHB)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz GUNA_SK) fc None m (seg_rom asegs))) cf ->
  g_size g <> 0 -> gz_used g <= gz_used g0 -> uA_from g -> - POS_MAX < x_pos (g_x g) -> frm0 fc ->
  implMA (un_j2 gops gfuel ch g) st uA_Q cf.
Proof.
  intros crs lvs Σ' PM' mo' st m g j0 j8 j16 j24 j32 j40 j48 j56 j72 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
         F fc cf Hb1 Hb2 Hinv FR HM' HFD HA Hs Hused Hfrom Hp1 Hfc.
  pose proof uA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hres as (Hfk1 & Hfk2 & Hfk3 & Hc0 & Hcf0 & Hc1 & Hc2 & Hl2).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite uA_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (uA_stkS m _ _ _ _ _ _ _ _ _ FR) as STKf.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (uA_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & _ & _ & _ & _ & _ & _ & _ & Hfile & Hgok & _ & _ & _ & _ & Esk).
  subst skip.
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16 & _).
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof Hch as Hchi. unfold in_int in Hchi.
  assert (Hbud : forall g' : G, x_have (g_x g') <> 0 ->
            crs + cr_of FGz_error <= cr_of FGzungetc /\ (lvs + lv_of FGz_error <= lv_of FGzungetc)%nat)
    by (intros g' _; split; lia).
  unfold un_j2. eapply sk_gbind; try first [exact gbind_mbind | exact Hnobs].
  destruct (Z.eq_dec (g_skip g) 0) as [Ek0|Ek].
  - (* no skip pending *)
    eapply skA_pending0; try first [exact gret_mret | exact Ek0].
    cbv beta. rewrite un_k_ok.
    rewrite Ek0 in GH.
    destruct (Z.ltb_spec ch 0) as [Hneg|Hpos].
    + rewrite gret_mret.
      eapply (uA_exit_same crs lvs Σ' PM' mo' st m g F fc _ cf ltac:(lia) ltac:(lia) Hinv STKf HM' HA);
        [ intros ms <-; eapply (gunA_wsk_none_neg RT AF);
            first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
                  | exact INA | exact FR | exact STK | exact GH | exact MI | lia]
        | exact Hused | exact (proj1 Hfrom) | exact (proj2 Hfrom) | exact Hfc ].
    + eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
      { intros ms <-. eapply (gunA_wsk_none RT AF);
          first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
                | exact INA | exact FR | exact STK | exact GH | exact MI | lia]. }
      intros c1 HA1x.
      destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HK & HA1). clear HA1x.
      destruct HK as (xra' & t0' & t1' & t2' & x0' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & x4' & x5' & x6' & x7' &
                      x8' & x9' & x10' & x11' & t3' & t4' & t5' & m1 & j0' & j8' & j16' & j24' & j32' & j40' & j48' & j56' &
                      j72' & -> & FR1 & ST1 & _ & MU1 & WM1 & MI1).
      pose proof (uA_inv_same crs lvs Σ' st m m1 g Hinv STKf MU1 WM1 MI1) as Hinv1.
      exact (uA_push crs lvs Σ' PM' mo' st m1 g j0' j8' j16' j24' j32' j40' j48' j56' j72' xra' t0' t1' t2' x0' a0' a1' a2'
               a3' a4' a5' a6' a7' x4' x5' x6' x7' x8' x9' x10' x11' t3' t4' t5' F fc c1 ltac:(lia) ltac:(lia) (Hbud _)
               Hinv1 FR1 HM' HFD HA1 Hs Hused Hfrom Hp1 ltac:(lia) Hfc).
  - (* a skip pending: the loop's registers and spills, then the loop *)
    eapply skA_pending; try first [exact gret_mret | exact gbind_mbind | exact Ek].
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
    { intros ms <-. eapply (gunA_wsk_loop RT AF);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
              | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact MI | lia]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HL & HA1). clear HA1x.
    destruct HL as (xra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
                    j0' & w8' & w16' & w24' & -> & FR1 & ST1 & _ & MU1 & WM1 & MI1).
    pose proof (uA_inv_frame crs lvs Σ' st m m1 g Hinv STKf MU1 WM1 MI1) as Hinv1.
    exact (uA_loop gfuel crs lvs Σ' PM' mo' g st m1 j0' w8' w16' w24' xra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3'
             t4' t5' t6' F fc c1 Hb1 Hb2 Hinv1 FR1 HM' HFD HA1 Ek Hs Hused Hfrom Hp1 Hfc).
Qed.

(** From the entry test (J1): refused (a serious error, no stall, no output buffer: -1), or on to the skip test (a
    read handle has no stall: [gz_er]'s again = 0). *)
Lemma uA_j1 : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem) (g : G)
    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGzungetc ->
  (lvs + lv_of FGz_fetch + lv_of FGz_error <= lv_of FGzungetc)%nat ->
  uA_inv crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -192)
    (gunA_frE ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (mkR xra (wz (usp + -192)) gp tp t0 t1 t2 (wz ch) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
                 (wz SHB) (wz (A ≫ 3)) s4 (wz (A + 72)) (wz ((A + 72) ≫ 3 + SHB)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz GUNA_J1) fc None m (seg_rom asegs))) cf ->
  same_pos g0 g -> ((g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) -> g_size g <> 0) ->
  - POS_MAX < x_pos (g_x g0) -> frm0 fc ->
  implMA (un_j1 gops gfuel ch g) st uA_Q cf.
Proof.
  intros crs lvs Σ' PM' mo' st m g j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4
         t5 t6 F fc cf Hb1 Hb2 Hinv FR HM' HFD HA Hsp0 Hsz Hp0 Hfc.
  pose proof uA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hres as (Hfk1 & Hfk2 & Hfk3 & Hc0 & Hcf0 & Hc1 & Hc2 & Hl2).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite uA_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (uA_stkE m _ _ _ _ _ _ _ _ _ _ _ FR) as STKf.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (uA_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & _ & _ & _ & _ & _ & _ & _ & Hfile & Hgok & _ & _ & _ & _ & _).
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & Hob &
                                  Hjk & Hbuf & Eag).
  pose proof Hgok as (_ & _ & _ & _ & _ & Ok6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok18 & _).
  unfold in_int in Ok18.
  pose proof Hsp0 as (P1 & P2 & P3 & P4 & P5).
  assert (Hused : gz_used g <= gz_used g0) by (rewrite (same_pos_used g0 g Hsp0); lia).
  assert (Hfrom : uA_from g) by (split; [exact P5| lia]).
  assert (Hp1 : - POS_MAX < x_pos (g_x g)) by lia.
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  rewrite Eag in GH.
  destruct (un_refused g) eqn:Eref.
  - (* refused: -1 *)
    rewrite (un_j1_refused gops gfuel ch g Eref). rewrite gret_mret.
    assert (Href : g_err g <> 0 /\ g_err g <> -5 /\ g_size g = 0).
    { unfold un_refused, Z_OK, Z_BUF_ERROR in Eref.
      destruct (Z.eqb_spec (g_err g) 0); [discriminate Eref|].
      destruct (Z.eqb_spec (g_err g) (-5)); [discriminate Eref|].
      destruct (Z.eqb_spec (g_size g) 0); [| rewrite andb_false_r in Eref; discriminate Eref].
      split; [assumption| split; assumption]. }
    destruct Href as (N1 & N2 & E3).
    eapply (uA_exit_fr crs lvs Σ' PM' mo' st m g F fc _ cf ltac:(lia) ltac:(lia) Hinv STKf HM' HA);
      [ intros ms <-; eapply (gunA_wj1_refused RT AF);
          first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
                | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact MI | exact N1 | exact N2 | exact E3
                | lia]
      | exact Hused | exact P5 | lia | exact Hfc ].
  - (* on to the skip test *)
    rewrite (un_j1_go gops gfuel ch g Eref).
    eapply sk_gbind; try first [exact gbind_mbind | exact Hnobs].
    rewrite (un_unstall0 gops g Eag).
    eapply sk_gret; try exact gret_mret. cbv beta.
    assert (Hgo : g_err g = 0 \/ g_err g = -5 \/ g_size g <> 0).
    { destruct (Z.eq_dec (g_err g) 0) as [E|N1]; [left; exact E|].
      destruct (Z.eq_dec (g_err g) (-5)) as [E|N2]; [right; left; exact E|].
      destruct (Z.eq_dec (g_size g) 0) as [E|N3]; [| right; right; exact N3].
      exfalso. unfold un_refused, Z_OK, Z_BUF_ERROR in Eref. rewrite Eag, E in Eref.
      destruct (Z.eqb_spec (g_err g) 0); [contradiction|].
      destruct (Z.eqb_spec (g_err g) (-5)); [contradiction|]. discriminate Eref. }
    assert (Hs : g_size g <> 0).
    { destruct Hgo as [E|[E|N]]; [apply Hsz; left; exact E| apply Hsz; right; exact E| exact N]. }
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
    { intros ms <-. eapply (gunA_wj1_noag RT AF);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
              | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact MI | exact Hgo | lia]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HK & HA1). clear HA1x.
    destruct HK as (xra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
                    j0' & j8' & j16' & j24' & j32' & j40' & j48' & j56' & j72' & -> & FR1 & ST1 & _ & MU1 & WM1 & MI1).
    pose proof (uA_inv_frame crs lvs Σ' st m m1 g Hinv STKf MU1 WM1 MI1) as Hinv1.
    exact (uA_sk crs lvs Σ' PM' mo' st m1 g j0' j8' j16' j24' j32' j40' j48' j56' j72' xra' t0' t1' t2' a0' a1' a2' a3' a4'
             a5' a6' a7' t3' t4' t5' t6' F fc c1 Hb1 Hb2 Hinv1 FR1 HM' HFD HA1 Hs Hused Hfrom Hp1 Hfc).
Qed.

(** At the entry, the frame pushed (writes in [usp - 192, usp) only): the invariant, nothing spent. *)
Lemma uA_entry_inv : forall m1, munch [(usp - 192, usp)] mE m1 -> wmono asegs mE m1 -> mem_inv asegs m1 ->
  gzh sE mE A (Some g0) -> gz_er (Some g0) -> rd_ok rd_eof (Some g0) sE ->
  uA_inv 0 0 Σ sE m1 g0.
Proof.
  intros m1 MU WM MI1 Hgf Her Hrok.
  pose proof uA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof (Hheap _ _ _ _ _ _ _ HenvE0) as Hbelow.
  assert (Henv1 : env c sE m1 (owned (Some g0)) (wz (usp + -192)) tp lo).
  { apply (Lpush c sE mE m1 (owned (Some g0)) sp (wz (usp + -192)) tp lo HenvE0); [rewrite uA_sp'; lia| | exact WM| exact MI1].
    eapply munch_weaken; [| exact MU]. intros xq Hxq. cbn [outside] in Hxq |- *. destruct Hxq as [Hxq _].
    split; [| exact I]. lia. }
  pose proof (Lloc c sE mE m1 sp [] (usp - 192) MU WM ltac:(do 3 eexists; split; [exact HenvE0| lia])) as Fr1.
  assert (KEEP : keeps asegs (fp_of addr (owned (Some g0))) mE m1).
  { apply (disj_all_keeps asegs _ _ mE m1 MU WM). unfold disj_all. refine (Forall_impl _ _ Hbelow).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri sE sE mE m1 _ g0 Hgf
                (proj1 (pf_api_read g0 Her Hm0 g0 eq_refl)) KEEP) as Hgf1.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ mE m1 _ lo HartE LOW MU WM).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP in *. lia. }
  refine (conj _ (conj (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Fr1 (Z.le_refl _) (fun _ _ => I))
            (conj Hgf1 (conj Her (conj Hm0 (conj Hrok (conj ART1 (conj eq_refl (conj eq_refl (conj eq_refl
            (conj _ (conj _ (live_keep_refl _ _ _))))))))))))).
  - split; [exact Henv1| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]].
  - lia.
  - lia.
Qed.

(** From gzungetc's entry, a read handle: gz_look when fresh (it returns to the entry test), then the entry test. *)
Lemma uA_entry : forall (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  fdfs_only PMc -> mat_stable PMc -> frm0 fc ->
  gzh sE mE A (Some g0) -> gz_er (Some g0) -> rd_ok rd_eof (Some g0) sE -> - POS_MAX < x_pos (g_x g0) ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz ch) (wz A) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc GUNA mE)) cf ->
  implMA (gzungetc gops gfuel ch (Some g0)) sE uA_Q cf.
Proof.
  intros t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc PMc cf Hfd Hms Hfc Hgf Her Hrok Hp1 HA.
  pose proof uA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hres as (Hfk1 & Hfk2 & Hfk3 & Hc0 & Hcf0 & Hc1 & Hc2 & Hl2).
  pose proof HenvE as (HenvE0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof HcallE as (ST0 & _ & _ & _ & _).
  pose proof (Lmi _ _ _ _ _ _ _ HenvE0) as MI.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
  destruct (uA_rel sE mE g0 Hgf Hm0) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst &
    ao & pad0 & pad1 & p1 & p2 & GH & _ & _ & _ & _ & _ & _ & _ & _ & Hgok & _ & Ehw & _ & _ & _).
  subst how.
  pose proof Hgok as (Ok1 & Ok2 & _ & _ & _ & _ & _ & _ & Ok9 & _).
  unfold in_int in Ok9.
  destruct (Her g0 eq_refl Hm0) as (Ehow & Edir & Eain & Heof & Hhv & _).
  assert (INA : In (A, 248) (rt_live RT Σ)).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof (af_client_consts RT AF Σ mE HartE) as CC.
  rewrite (un_unfold gops gfuel ch g0 Hm0).
  (* not fresh: straight to the entry test *)
  assert (ENT : (g_how g0 <> LOOK \/ x_have (g_x g0) <> 0) ->
                implMA (gbind gops (gret gops g0) (un_j1 gops gfuel ch)) sE uA_Q cf).
  { intros Hne.
    eapply sk_gbind; try first [exact gbind_mbind | exact Hnobs].
    eapply sk_gret; try exact gret_mret. cbv beta.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
    { intros ms <-. eapply (gunA_wentry RT AF);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact HartE
              | exact LOW | exact INA | exact ST0 | exact CC | exact GH | exact MI | exact Hne | lia]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ _ _ c1 HA1x) as (ms1 & HJ & HA1). clear HA1x.
    destruct HJ as (xra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
                    j0' & j8' & j16' & j24' & j32' & j40' & j48' & j56' & j64' & j72' & j80' & -> & FR1 & ST1 & _ & MU1 &
                    WM1 & MI1).
    pose proof (uA_entry_inv m1 MU1 WM1 MI1 Hgf Her Hrok) as Hinv1.
    assert (Hsz2 : (g_err g0 = Z_OK \/ g_err g0 = Z_BUF_ERROR) -> g_size g0 <> 0).
    { intros _. destruct Hne as [N|N].
      - destruct Ehow as [E|(_ & _ & Sz)]; [exfalso; exact (N E)| exact Sz].
      - specialize (Hhv N). lia. }
    exact (uA_j1 0 0%nat Σ PMc mo0 sE m1 g0 j0' j8' j16' j24' j32' j40' j48' j56' j64' j72' j80' xra' t0' t1' t2' a0' a1'
             a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F fc c1 ltac:(lia) ltac:(lia) Hinv1 FR1 Hms Hfd HA1 (same_pos_refl g0)
             Hsz2 Hp1 Hfc). }
  destruct (Z.eqb_spec (g_how g0) LOOK) as [Ehl|Nhl]; cbn [andb]; [| exact (ENT (or_introl Nhl))].
  destruct (Z.eqb_spec (x_have (g_x g0)) 0) as [Eh0|Nh0]; [| exact (ENT (or_intror Nh0))].
  clear ENT.
  (* a fresh read handle: gz_look first *)
  eapply sk_gbind; try first [exact gbind_mbind | exact Hnobs].
  eapply sk_gbind; try first [exact gbind_mbind | exact Hnobs].
  rewrite Eh0, Ehl in GH.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
  { intros ms <-. eapply (gunA_wtolook RT AF);
      first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact HartE
            | exact LOW | exact INA | exact ST0 | exact CC | exact GH | exact MI | lia]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ _ _ c1 HA1x)
    as (ms1 & (a1' & a2' & a3' & a4' & a5' & a6' & a7' & m1 & j0' & j8' & j16' & j24' & j32' & j40' & j48' & j56' & j64' &
               j72' & j80' & -> & FR1 & ST1 & GH1 & MU1 & WM1 & MI1) & HA1).
  clear HA1x.
  pose proof (uA_entry_inv m1 MU1 WM1 MI1 Hgf Her Hrok) as Hinv1.
  pose proof Hinv1 as (Henv1 & Hfr1 & Hgf1 & _ & _ & _ & ART1 & _).
  pose proof (LOOKA g0 A Eh0) as LKC. unfold gz_contract_A, call_contract_A in LKC. rewrite Hpcl in LKC.
  eapply implMA_mono.
  { eapply LKC.
    - exact Henv1.
    - cbv beta. split; [split; [split; [exact Hgf1| reflexivity]|]; split; [exact Hm0|]; split; [exact Her| exact Hrok]|].
      exact (uA_eca _ _ _ _ _ _ (proj1 Henv1)).
    - constructor.
    - rewrite uA_sp'. pose proof Hstk as (_ & Hs2 & _). lia.
    - rewrite uA_sp'. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PMc mo0 Hfd).
    - exact (pin_mat_stable PMc mo0 Hms).
    - exact ART1.
    - unfold call_ok. rewrite uA_sp'. split; [exact ST1|]. split; [exact LOW|]. split; [ul|]. split; [ul|].
      clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite uA_sp'. lia.
    - lia.
    - lia.
    - lia.
    - exact HA1. }
  intros [ga ra'] s' cf' (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2). cbv beta. cbn [fst snd] in LK2 |- *.
  destruct (ASTA_unpack RT Σ2 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as [[(Ee0 & Hr & Hmga & Hgfa & Hera & Hroka) [Hposa Hlra]] _].
  cbn [fst snd] in Ee0, Hr, Hmga, Hgfa, Hera, Hroka, Hposa, Hlra, Henv2.
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite uA_sp' in STK2.
  rewrite ret_pc_even in HC' by (unfold GUNA_J1; lia).
  assert (FR2 : rw_cells asegs m2 (usp + -192)
                  (gunA_frE ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0' j8' j16' j24' j32' j40' j48' j56' j64' j72' j80')).
  { apply (rw_cells_agree_nw asegs m1 m2 _ _ FR1). intros yq Hyq.
    apply (Labove c sE s' m1 m2 (wz (usp + -192)) ERRNO_IV yq Hfr2); [rewrite uA_sp'; lia| apply uA_out_errno; lia]. }
  assert (Hinv2 : uA_inv (cr_of FGz_look) (lv_of FGz_look) Σ2 s' m2 ga).
  { refine (conj Henv2 (conj (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono c sE s' m1 m2 sp (wz (usp + -192)) ERRNO_IV ERRNO_IV Hfr2
                                                             ltac:(rewrite uA_sp'; lia) (fun x H => H)))
             (conj Hgfa (conj Hera (conj Hmga (conj Hroka (conj ART2 (conj FRS2 (conj SP2 (conj VS2 (conj _ (conj _ LK2)))))))))))).
    - lia.
    - lia. }
  eapply sk_gret; try exact gret_mret. cbv beta.
  assert (Hsz2 : (g_err ga = Z_OK \/ g_err ga = Z_BUF_ERROR) -> g_size ga <> 0).
  { intros Herr0. destruct Hr as [E|E]; [exact (proj1 Hlra E)|].
    destruct (proj2 Hlra E) as [N1 N2]. destruct Herr0; contradiction. }
  exact (uA_j1 (cr_of FGz_look) (lv_of FGz_look) Σ2 (fun _ => True) (cfg_model cf') s' m2 ga j0' j8' j16' j24' j32' j40'
           j48' j56' j64' j72' j80' (wz GUNA_J1) v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 FF2 fc2 cf' ltac:(lia) ltac:(lia)
           Hinv2 FR2 mat_stable_true fdfs_only_true (asta_pin RT Σ2 _ _ cf' HC') Hposa Hsz2 Hp1 Hfc2).
Qed.

End Paths.

Theorem gzungetc_okA :
  gzungetc_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live
    cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Proof.
  unfold gzungetc_stmtA, gz_contract_A, call_contract_A. intros f file ch Hc Hapi Hroom Hpos1.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as (Ha0 & [Hf Ha1] & Hrok & _). subst a0 a1. rewrite gzw_wz in HA.
  rewrite Hpc in HA.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hcall as (ST0 & LOW & LRT & USPH & USP16).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (af_sp0_win RT AF Σ m HART) as SPW. pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hssep.
  pose proof Hstk as (Hstk1 & _).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (LOS : 0x7fff7f800000 <= lo) by ul.
  assert (LO192 : lo <= usp - 192) by ul.
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
  unfold in_int in Hc.
  (* the frame push's writes: the runtime, the env and the owned blocks after them *)
  assert (AM : forall m', munch [(usp - 192, usp)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HART LOW MU' WM').
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. ul. }
  assert (ENV0 : forall m', munch [(usp - 192, usp)] m m' -> wmono asegs m m' -> mem_inv asegs m' ->
                  env c s m' (owned f) sp tp lo /\ frame c s s m m' sp []).
  { intros m' MU' WM' MI'. apply (Lown c s m m' (owned f) sp tp lo Henv0); [| exact WM'| exact MI'].
    eapply munch_weaken; [| exact MU']. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  (* 1.4: the contract's frame is ERRNO_IV and its post carries errno's cell (law_errno_cellA) *)
  assert (ENV : forall m', munch [(usp - 192, usp)] m m' -> wmono asegs m m' -> mem_inv asegs m' ->
                  env c s m' (owned f) sp tp lo /\ frame c s s m m' sp ERRNO_IV /\ errno_cellA m').
  { intros m' MU' WM' MI'. destruct (ENV0 m' MU' WM' MI') as [E1 F1].
    split; [exact E1|]. split; [exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV F1 (Z.le_refl _) (fun _ _ => I))|].
    destruct (law_errno_cellA _ _ _ _ _ _ _ E1 Htp) as ([e0 Er0] & _). exists e0.
    assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite Htp; apply unsigned_lit; unfold TP_A; clear; lia).
    rewrite ETP0 in Er0. exact Er0. }
  assert (KEEP : forall m', munch [(usp - 192, usp)] m m' -> wmono asegs m m' -> keeps asegs (fp_of addr (owned f)) m m').
  { intros m' MU' WM'. apply (disj_all_keeps asegs _ _ m m' MU' WM'). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  destruct f as [g|].
  2:{ (* NULL: -1 *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file.
    unfold gzungetc. rewrite gret_mret.
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
    { intros ms <-.
      first [eapply (gunA_wnull RT AF) with (A := 8) | eapply (gunA_wnull RT AF) | eapply gunA_wnull with (A := 8)
            | eapply gunA_wnull];
        first [exact ST0 | exact MI | exact LO192 | exact USPH | exact LOS | reflexivity | lia | ul]. }
    intros c' HA'. exists Σ.
    split; [| split; [reflexivity| split; [lia| split; [reflexivity| split; [reflexivity| split; [lia|
      exact (live_keep_refl _ _ _)]]]]]].
    destruct (asta_unpin RT Σ PMc mo0 _ c' HA') as [HA'' _].
    apply (asta_mono RT Σ (fun _ => True) _ _ c' (asta_true RT Σ PMc _ c' HA'')).
    intros ms (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU' & WM' & MI' & ST' & _).
    destruct (ENV m' MU' WM' MI') as (Henv' & Hfr' & Hec').
    split.
    - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
      split; [split; [exact Henv'| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
      split; [exact Hfr'|]. split; [apply keeps_nil|].
      cbn [fst snd]. split; [| split; [intros g' E; discriminate E| split; [exact (pot_keep_refl _)| exact Hec']]].
      unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite gzw_wz; reflexivity| exact I]|].
      split; [lia|]. split; [exact (gz_step_same None 0 ltac:(lia))| intros g' E; discriminate E].
    - cbn [ms_mem]. split; [exact (AM m' MU' WM')| split; [exact MI'| exact ST']]. }
  (* a handle: its head cells, its block live, 8-aligned and below the stack *)
  pose proof Hf as Hf'. destruct Hf' as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file.
  destruct (Hapi g eq_refl) as (Hsrc & _ & _).
  pose proof (api_er (Some g) Hapi) as Her.
  pose proof Hgok as (_ & _ & _ & Ok4 & _).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. inversion HHB as [|? ? HAlo _]. cbn [snd] in HAlo.
  assert (INA : In (addr (g_self g), 248) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (af_live_range RT AF Σ m _ _ HART INA) as (HAp0 & HAe & _).
  pose proof (af_client_consts RT AF Σ m HART) as CC.
  pose proof (Hroom g eq_refl) as HU. rewrite Z.add_0_r in HU. fold (gz_used g) in HU.
  pose proof (Hpos1 g eq_refl) as Hp1.
  destruct (Z.eq_dec (g_mode g) GZ_READ) as [Hm|Hm].
  2:{ (* not a read handle: -1 *)
    destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                      p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    destruct (uA_hd_any g m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hhead) as (jk & GHj).
    unfold in_int in Ok4.
    rewrite (un_notread gops gfuel ch g Hm). rewrite gret_mret.
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
    { intros ms <-. eapply (gunA_wnotread RT AF) with (lo := lo);
        first [exact HAp0 | exact HA8 | exact USPH | exact LOS | exact LO192 | exact HART | exact LOW | exact INA
              | exact ST0 | exact CC | exact GHj | exact MI | exact Hm | (unfold GZ_STATE_SIZE in *; lia) | ul | lia]. }
    intros c' HA'. exists Σ.
    split; [| split; [reflexivity| split; [lia| split; [reflexivity| split; [reflexivity| split; [lia|
      exact (live_keep_refl _ _ _)]]]]]].
    destruct (asta_unpin RT Σ PMc mo0 _ c' HA') as [HA'' _].
    apply (asta_mono RT Σ (fun _ => True) _ _ c' (asta_true RT Σ PMc _ c' HA'')).
    intros ms (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU' & WM' & MI' & ST' & _).
    destruct (ENV m' MU' WM' MI') as (Henv' & Hfr' & Hec').
    pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m' _ g Hf Hsrc
                  (KEEP m' MU' WM')) as Hfm.
    split.
    - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
      split; [split; [exact Henv'| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
      split; [exact Hfr'|]. split; [apply keeps_nil|].
      cbn [fst snd]. split; [| split; [exact Hrok| split; [exact (pot_keep_refl _)| exact Hec']]].
      unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite gzw_wz; reflexivity| exact Hfm]|].
      split; [lia|]. split; [exact (gz_step_same (Some g) 0 ltac:(lia))| exact Hapi].
    - cbn [ms_mem]. split; [exact (AM m' MU' WM')| split; [exact MI'| exact ST']]. }
  eapply (uA_entry ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g ch Σ);
    first [exact Henv | exact HART | exact Hcall | exact Hceil | exact Hlo | exact Hfk | exact Hcr | exact Hlvr | exact Hm
          | exact HAp0 | exact HA8 | exact HAlo | exact Hfd | exact Hms | exact Hfc | exact Hf | exact Her | exact Hrok
          | exact Hp1 | exact HA | exact HU | (unfold in_int; lia) | lia].
Qed.

End Main.

