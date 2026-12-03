(* SPDX-License-Identifier: MIT *)
(** * GzAW.PGzprintfA — gzvprintf on gzio's ASan image, zlib 1.4

    1.4's gzvprintf (patched ASan link 0x8a11c .. 0x8a824; a 128-byte frame
    saving ra and s0-s11 at 24..120, three spill slots at 0, 8, 16) first clears the error stall
    (gz_error(state, Z_OK, NULL)), runs gz_init when nothing is allocated and gz_zero for a pending skip, VACATES
    the second half of [in] inline (gz_comp), formats with vsnprintf after the pending input, and vacates again by
    a call of gz_vacate (GzAW/PGzprintfTailA).  gz_comp's contract leaves nothing pending, so the memmove arms and
    the stalled-write arms ("stalled write on gzprintf") do not arise on the model's paths and are not walked.
    - [gzvprintf_stmtAr]: gzvprintf's contract (this file states it): gzprintf_stmtAr (GzWriteContractsA) less
      gzprintf's own fake frame (its [+ 1]): the refund form at [cr_flusho + (C + K) * zlen out + 2 * cr_of FGz_error],
      X = ERRNO_IV, errno's cell in the pre and R (the 1.3.1 text had [cr_flusho + (C + K) * zlen out], X = [] and
      no errno cell: 1.4 calls gz_error and reaches gz_comp, which may store errno; s1 stub states the
      same text).
    - the walks (Section VWalks, 13 stretches): [vp_w0x] / [vp_w0e] (the entry: a handle not writing, or to
      gz_error's entry), [vp_w2i] / [vp_w2s] (the size test), [vp_w3f] / [vp_w3s] / [vp_w5s] (a callee's -1 or 0),
      [vp_w4z] / [vp_w4n] (the skip test), [vp_w6z] / [vp_w6n] / [vp_w6c] / [vp_w7] (the inlined first vacate),
      [vp_w8f] / [vp_w8x] (the error test), [vp_w9z] / [vp_w9p] / [vp_w9v] (to vsnprintf), [vp_w10z] / [vp_w10b] /
      [vp_w10a] (the length tests), [vp_w11] (the two stores, to gz_vacate), [vp_w12l] / [vp_w12x] (the last error
      test); [vp_w0null] (a NULL handle).
    - the stitching (Section GzvprintfS), bottom-up: the invariant [VPG] / [VPI] inside the frame, [vp_finish],
      [vp_fin], [vp_vac] (gz_vacate by [gz_vacate_stmtA], GzAW/PGzprintfTailA), [vp_from_f] (vsnprintf by
      [IcptSnA.vsn_callA]), [vp_from_e], [vp_from_v] (gz_comp by [gz_comp_stmt2A]), [vp_from_s] (gz_zero by
      [gz_zero_stmt2A]), [vp_from_re] (gz_init by [gz_init_stmtA]), and [gzvprintf_okA : gzvprintf_stmtAr]
      (gz_error by [gz_error_stmtA]).  The callees' contracts, entries and budgets are Section hypotheses.
    - [vp_mbind_assoc]: the model monad's bind is associative (functional extensionality), for the model's bound
      gz_vacate, which the compiler inlines. *)

From Stdlib Require Import ZArith List Lia Bool FunctionalExtensionality Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac
  Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzP Require Import GzCall GzZFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import ImplMA GzContractsA GzKeepA KitA WalkA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require IcptSnA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import GzLibContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzC3 Require GzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzC3 Require Import GzVLists.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAS Require Import GzLeafA GzWalkAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAW Require Import KitAW GzCreditA GzSzA GzWriteContractsA PGzflushA
  PGzprintfTailA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

Section Gzprintf.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable gfuel : nat.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable wr_ok : St -> Z -> Prop.
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable fk_of : gz_fn -> nat.
Variable cr_of : gz_fn -> Z.
Variable lv_of : gz_fn -> nat.
Variables (C K : Z) (phi : DS -> Z) (PHI0 : Z).

Local Notation car := (call_contract_Ar addr env frame cl_live cl_frames RT nstep).
Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation flusho := (cr_flusho C K phi PHI0 (cr_of FGz_init)).
Local Notation backo := (cr_backo C K phi).
Local Notation at_file := (GzContracts.at_file asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_api := (GzContracts.res_api asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** gzvprintf(file, format, va): [GzPrintf.gzvprintf_stmt]'s text in the refund form, as gzprintf_stmtAr without
    gzprintf's own fake frame (its [+ 1]): the format by IcptSnA's [fmt_inA], the va_list at [VA] in memory, and
    where they lie as vsnprintf's contract needs ([vsn_placeA]); zlib 1.4: gz_error's credit twice (the stall
    clear, and at most one stalled message on a path), ERRNO_IV and errno's cell. *)
Definition gzvprintf_stmtAr : Prop :=
  forall (f : option G) (file Fm VA : Z) (fmt : list Z) (args : list gz_arg) (slots : list word) (out : list Z),
  gvsnprintf gops fmt args = Some out -> IcptSnA.vsn_shapeA fmt args -> zlen out <= GzPrintf.SN_TEXT_MAX ->
  gz_room f GzPrintf.SN_TEXT_MAX -> api_ok f ->
  car (pc_of FGzvprintf) (stack_of FGzvprintf) (fk_of FGzvprintf) (flusho f + (C + K) * zlen out + 2 * cr_of FGz_error)
    (fun r => backo (fst r)) (lv_of FGzvprintf) (owned f) (gzvprintf gops gfuel f fmt args) ERRNO_IV []
    (fun r => owned (fst r))
    (fun _ s m sp a0 a1 a2 _ _ _ _ _ =>
       at_file f file s m a0 /\ IcptSnA.fmt_inA asegs m Fm VA fmt /\ a1 = wz Fm /\ a2 = wz VA
       /\ GzPrintf.vargs asegs m (bv_unsigned sp) VA slots args /\ IcptSnA.vsn_placeA Fm VA fmt slots args
       /\ (IcptSnA.fmt_atA asegs Fm fmt -> exists L k, In (L, k) ACC_LITS /\ L <= Fm /\ Fm + zlen fmt + 1 <= L + k)
       /\ wr_okf wr_ok s f /\ errno_cellA m)
    (fun _ _ _ _ => (Fm, zlen fmt + 1) :: IcptSnA.str_bufs slots args)
    (fun r s' m' a0' => res_api f GzPrintf.SN_TEXT_MAX file r s' m' a0' /\ sz_keep f (fst r) /\ errno_cellA m').

End Gzprintf.

(* ------------------------------------------------------------------------- *)
(* gzvprintf's walks (0x8a11c, frame 128: three spill slots, then s11 .. s0, ra) *)
(* ------------------------------------------------------------------------- *)

(** gzvprintf's entry; the epilogue; gz_error's entry and its return. *)
Definition VP : Z := 0x8a0bc.
Definition VP_EP : Z := 0x8a460.
Definition VP_ERR : Z := 0x889f8.
Definition VP_RE : Z := 0x8a180.

(** gzvprintf's frame from its sp: three eight-byte spill slots, then s11 down to s0, then ra. *)
Definition vp_frame (j0 j1 j2 : list byte) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra : word) : list cell :=
  [CB 8 j0; CB 8 j1; CB 8 j2; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0;
   C8 ra].

Section VWalks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (A : Z) (have pos fd path want direct how start eof past level strategy reset skip seek msg : Z).
Variables (pad0 pad1 : list byte).

Local Notation head nxt mode size inp outp err :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek err msg
           pad0 pad1).

Hypothesis HA0 : 0 < A.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAh : A + 248 < 2 ^ 47.

(** The head with its [again] word (bytes 76..79: pad0's 8..12) as a C4 cell, so that [lw] reads a word
    (GzAW/PGzputcA's [hd_again]). *)
Definition vp_hd_ag (nxt mode size inp outp err again : Z) : list cell :=
  [C4 (wz have); CB 4 (firstn 4 pad0); C8 (wz nxt); C8 (wz pos);
   C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
   C4 (wz direct); CB 4 (firstn 4 (skipn 4 pad0)); C4 (wz how); C4 (wz again);
   C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
   C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 pad0)); C8 (wz msg)].

Lemma vp_hd_again : forall (m : mem) (nxt mode size inp outp err again : Z),
  length pad0 = 16%nat -> length pad1 = 4%nat -> firstn 4 (skipn 8 pad0) = le4 (wz again) ->
  rw_cells asegs m A (head nxt mode size inp outp err) -> rw_cells asegs m A (vp_hd_ag nxt mode size inp outp err again).
Proof.
  intros m nxt mode size inp outp err again LP0 LP1 HAG GH. unfold gz_head in GH.
  apply (rw_cells_recast m A _ _ GH).
  - unfold vp_hd_ag. cbn [cells_wf cell_wf]. rewrite ?length_firstn, ?length_skipn, LP0, LP1.
    repeat split; reflexivity.
  - unfold vp_hd_ag. cbn [cells_bytes cbytes]. rewrite HAG. reflexivity.
Qed.

(** From the entry, a handle not writing, or with an error and no EAGAIN pending: the frame, the tests, to the
    epilogue with Z_STREAM_ERROR (-2) in a0. *)
Lemma vp_w0x : forall (Σ : rts RT) (usp lo nxt mode size inp outp err again : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk asegs m lo usp -> lo <= usp - 128 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  client_consts m -> rw_cells asegs m A (head nxt mode size inp outp err) ->
  - 2 ^ 31 <= mode < 2 ^ 31 -> - 2 ^ 31 <= err < 2 ^ 31 ->
  length pad0 = 16%nat -> length pad1 = 4%nat ->
  firstn 4 (skipn 8 pad0) = le4 (wz again) -> - 2 ^ 31 <= again < 2 ^ 31 ->
  (mode <> GZ_WRITE \/ (err <> 0 /\ again = 0)) -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (m' : mem) (j0 j1 j2 : list byte)
                               (r0 t0' t1' t2' x0 x1 b1 b2 b3 b4 b5 b6 b7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3' t4' t5' t6' : word),
      ms' = MS (mkR r0 (wz (usp + -128)) gp tp t0' t1' t2' x0 x1 (wz (-2)) b1 b2 b3 b4 b5 b6 b7 x2 x3 x4 x5 x6 x7 x8 x9
                    x10 x11 t3' t4' t5' t6')
               F (wz VP_EP) fc None m' (seg_rom asegs)
      /\ rw_cells asegs m' (usp + -128) (vp_frame j0 j1 j2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)
      /\ stk asegs m' lo (usp + -128)
      /\ munch [(usp - 128, usp)] m m' /\ wmono asegs m m' /\ mem_inv asegs m')
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc VP m).
Proof.
  intros until m. intros HA LOW IN ST LO SPH LOS HAlo CC GH Hm He LP0 LP1 HAG Hag HN MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, VP, VP_EP, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *. unfold GZ_WRITE in HN.
  pose proof (vp_hd_again m nxt mode size inp outp err again LP0 LP1 HAG GH) as GH'. clear GH. unfold vp_hd_ag in GH'.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 128, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 128, usp)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 128%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 128 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 14 lstep.
  (* mv s1,a0; li a0,-2; beqz s1 *)
  do 3 zstep. br K0.
  (* mv s2,a2; mv s3,a1; the shadow base; the check on mode; lw mode *)
  do 10 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  do 3 zstep. brf K2.
  1: (apply evt_done; do 31 eexists; split; [reflexivity|];
      split; [unfold vp_frame; exact FR|]; split; [exact ST|];
      split; [first [exact MU | replace (usp - 128) with (usp + -128) by lia; exact MU]|]; split; [exact WM| exact MI]).
  apply mod64_int_eq_l in K2; [|lia|lia].
  destruct HN as [HN|(HE & HAG0)]; [exfalso; exact (HN K2)|].
  (* the check on err; lw err *)
  do 5 zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K4.
  1: (exfalso; apply HE; destruct (Z_lt_le_dec err 0) as [Hn|Hp];
      [replace (err mod 2 ^ 64) with (err + 2 ^ 64) in K4 by (apply Z.mod_unique with (-1); lia); lia
      | rewrite Z.mod_small in K4 by lia; lia]).
  subst again.
  (* the check on again; lw again; beqz: to the epilogue *)
  do 5 zstep. first [if_lit | br K5].
  zstep. rewrite ?sx32_wz by lia.
  zstep. first [if_lit | if_true].
  apply evt_done; do 31 eexists; split; [reflexivity|].
  split; [unfold vp_frame; exact FR|]. split; [exact ST|].
  split; [first [exact MU | replace (usp - 128) with (usp + -128) by lia; exact MU]|]. split; [exact WM| exact MI].
Qed.

(** From the entry, a writing handle with no error, or an error with EAGAIN pending: the frame, the tests, to
    gz_error(state, Z_OK, NULL), its return at [VP_RE] (s1 = the state, s2 = va, s3 = the format, s0 = &err, s8 its
    shadow, s9 the shadow base). *)
Lemma vp_w0e : forall (Σ : rts RT) (usp lo nxt size inp outp err again : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk asegs m lo usp -> lo <= usp - 128 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  client_consts m -> rw_cells asegs m A (head nxt GZ_WRITE size inp outp err) ->
  - 2 ^ 31 <= err < 2 ^ 31 ->
  length pad0 = 16%nat -> length pad1 = 4%nat ->
  firstn 4 (skipn 8 pad0) = le4 (wz again) -> - 2 ^ 31 <= again < 2 ^ 31 ->
  (err = 0 \/ again <> 0) -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (m' : mem) (j0 j1 j2 : list byte) (t0' t1' t2' t3' t4' t5' t6' : word),
      ms' = MS (mkR (wz VP_RE) (wz (usp + -128)) gp tp t0' t1' t2' (wz (A + 120)) (wz A) (wz A) (wz 0) (wz 0) a3 a4 a5
                    a6 a7 a2 a1 s4 s5 s6 s7 (wz ((A + 120) ≫ 3 + SHB)) (wz SHB) s10 s11 t3' t4' t5' t6')
               F (wz VP_ERR) fc None m' (seg_rom asegs)
      /\ rw_cells asegs m' (usp + -128) (vp_frame j0 j1 j2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)
      /\ stk asegs m' lo (usp + -128)
      /\ munch [(usp - 128, usp)] m m' /\ wmono asegs m m' /\ mem_inv asegs m')
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc VP m).
Proof.
  intros until m. intros HA LOW IN ST LO SPH LOS HAlo CC GH He LP0 LP1 HAG Hag HN MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, VP, VP_ERR, VP_RE, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof (vp_hd_again m nxt GZ_WRITE size inp outp err again LP0 LP1 HAG GH) as GH'. clear GH.
  unfold vp_hd_ag, GZ_WRITE in GH'.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 128, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 128, usp)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 128%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 128 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 14 lstep.
  do 3 zstep. br K0.
  do 10 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  do 3 zstep. first [if_lit | br K2].
  do 5 zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia.
  destruct (Z.eq_dec err 0) as [E0|EN].
  - subst err. zstep. first [if_lit | if_true].
    do 4 zstep.
    apply evt_done. do 11 eexists. split; [reflexivity|].
    split; [unfold vp_frame; exact FR|]. split; [exact ST|].
    split; [first [exact MU | replace (usp - 128) with (usp + -128) by lia; exact MU]|]. split; [exact WM| exact MI].
  - zstep. brf K4.
    1: (exfalso; apply EN; destruct (Z_lt_le_dec err 0) as [Hn|Hp];
        [replace (err mod 2 ^ 64) with (err + 2 ^ 64) in K4 by (apply Z.mod_unique with (-1); lia); lia
        | rewrite Z.mod_small in K4 by lia; lia]).
    destruct HN as [HN|HN]; [exfalso; exact (EN HN)|].
    do 5 zstep. first [if_lit | br K5].
    zstep. rewrite sx32_wz by lia.
    zstep. brf K6.
    1: (exfalso; apply HN; destruct (Z_lt_le_dec again 0) as [Hn|Hp];
        [replace (again mod 2 ^ 64) with (again + 2 ^ 64) in K6 by (apply Z.mod_unique with (-1); lia); lia
        | rewrite Z.mod_small in K6 by lia; lia]).
    do 4 zstep.
    apply evt_done. do 11 eexists. split; [reflexivity|].
    split; [unfold vp_frame; exact FR|]. split; [exact ST|].
    split; [first [exact MU | replace (usp - 128) with (usp + -128) by lia; exact MU]|]. split; [exact WM| exact MI].
Qed.

(** gz_init's entry and return; the skip test; gz_zero's entry and return; the inlined vacate. *)
Definition VP_INIT : Z := 0x8a7c4.
Definition VP_RI : Z := 0x8a1a4.
Definition VP_S : Z := 0x8a1ac.
Definition VP_ZERO : Z := 0x89bac.
Definition VP_RZ : Z := 0x8a1d0.
Definition VP_V : Z := 0x8a1d8.

(** The registers from gz_error's return on: s0 = &err, s1 = the state, s8 = err's shadow, s9 = the shadow base;
    from the size test on also s5 = &size and s10 = its shadow ([bregs]). *)
Local Notation eregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s10 s11 t3 t4 t5 t6 :=
  (mkR rr (wz (usp + -128)) gp tp t0 t1 t2 (wz (A + 120)) (wz A) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
       (wz ((A + 120) ≫ 3 + SHB)) (wz SHB) s10 s11 t3 t4 t5 t6).
Local Notation bregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6 :=
  (mkR rr (wz (usp + -128)) gp tp t0 t1 t2 (wz (A + 120)) (wz A) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (A + 40)) s6 s7
       (wz ((A + 120) ≫ 3 + SHB)) (wz SHB) (wz ((A + 40) ≫ 3 + SHB)) s11 t3 t4 t5 t6).

(** gz_error returned, nothing allocated (size = 0): to gz_init(state), its return at [VP_RI]. *)
Lemma vp_w2i : forall (Σ : rts RT) (usp nxt mode inp outp err : Z)
    (rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m A (head nxt mode 0 inp outp err) -> mem_inv asegs m ->
  evt asegs (fun ms' => exists a1' : word,
      ms' = MS (bregs (wz VP_RI) usp gp tp t0 t1 t2 (wz A) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
               F (wz VP_INIT) fc None m (seg_rom asegs))
    (MS (eregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s10 s11 t3 t4 t5 t6)
        F (wz VP_RE) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA IN GH MI.
  unfold VP_RE, VP_RI, VP_INIT in *. unfold gz_head in GH.
  do 5 zstep. first [if_lit | br K0].
  zstep. rewrite ?sx32_wz by lia.
  zstep. first [if_lit | if_false].
  do 2 zstep.
  apply evt_done. eexists. reflexivity.
Qed.

(** gz_error returned, the buffers exist (size <> 0): to the skip test. *)
Lemma vp_w2s : forall (Σ : rts RT) (usp nxt mode size inp outp err : Z)
    (rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m A (head nxt mode size inp outp err) -> 0 < size < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (fun ms' => exists a0' a1' : word,
      ms' = MS (bregs rr usp gp tp t0 t1 t2 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
               F (wz VP_S) fc None m (seg_rom asegs))
    (MS (eregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s10 s11 t3 t4 t5 t6)
        F (wz VP_RE) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA IN GH Hsz MI.
  unfold VP_RE, VP_S in *. unfold gz_head in GH.
  do 5 zstep. first [if_lit | br K0].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K1; [| exfalso; clear - K1 Hsz; Z.div_mod_to_equations; lia].
  apply evt_done. do 2 eexists. reflexivity.
Qed.

(** A callee (gz_init at [VP_RI], gz_zero at [VP_RZ]) returned -1: the handle's err, to the epilogue. *)
Lemma vp_w3f : forall (Σ : rts RT) (pcr usp nxt mode size inp outp err : Z)
    (rr gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  pcr = VP_RI \/ pcr = VP_RZ ->
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m A (head nxt mode size inp outp err) -> - 2 ^ 31 <= err < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (fun ms' => exists a1' : word,
      ms' = MS (bregs rr usp gp tp t0 t1 t2 (wz err) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
               F (wz VP_EP) fc None m (seg_rom asegs))
    (MS (bregs rr usp gp tp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
        F (wz pcr) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros Hpc HA IN GH He MI.
  unfold VP_RI, VP_RZ, VP_EP in *. unfold gz_head in GH.
  destruct Hpc as [-> | ->].
  - do 2 zstep. first [if_lit | if_true].
    do 2 zstep. first [if_lit | br K0].
    zstep. rewrite sx32_wz by lia.
    apply evt_done. eexists. reflexivity.
  - do 2 zstep. first [if_lit | if_true].
    do 2 zstep. first [if_lit | if_true].
    zstep. rewrite sx32_wz by lia.
    apply evt_done. eexists. reflexivity.
Qed.

(** gz_init returned 0: to the skip test. *)
Lemma vp_w3s : forall (usp : Z)
    (rr gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv asegs m ->
  evt asegs (fun ms' => exists a1' : word,
      ms' = MS (bregs rr usp gp tp t0 t1 t2 (wz 0) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
               F (wz VP_S) fc None m (seg_rom asegs))
    (MS (bregs rr usp gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
        F (wz VP_RI) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros MI.
  unfold VP_RI, VP_S in *.
  do 2 zstep. first [if_lit | if_false].
  apply evt_done. eexists. reflexivity.
Qed.

(** The skip test, a skip pending: to gz_zero(state), its return at [VP_RZ]. *)
Lemma vp_w4z : forall (Σ : rts RT) (usp nxt mode size inp outp err : Z)
    (rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m A (head nxt mode size inp outp err) -> skip <> 0 -> 0 <= skip < 2 ^ 63 -> mem_inv asegs m ->
  evt asegs (fun ms' => exists a1' : word,
      ms' = MS (bregs (wz VP_RZ) usp gp tp t0 t1 t2 (wz A) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
               F (wz VP_ZERO) fc None m (seg_rom asegs))
    (MS (bregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
        F (wz VP_S) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA IN GH Hsk0 Hsk MI.
  unfold VP_S, VP_RZ, VP_ZERO in *. unfold gz_head in GH.
  do 5 zstep. first [if_lit | br K0].
  zstep.
  zstep. brf K1.
  1: (exfalso; apply Hsk0; try rewrite Z.mod_small in K1 by lia; lia).
  do 2 zstep.
  apply evt_done. eexists. reflexivity.
Qed.

(** The skip test, no skip pending: to the inlined vacate. *)
Lemma vp_w4n : forall (Σ : rts RT) (usp nxt mode size inp outp err : Z)
    (rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m A (head nxt mode size inp outp err) -> skip = 0 -> mem_inv asegs m ->
  evt asegs (fun ms' => exists a0' a1' : word,
      ms' = MS (bregs rr usp gp tp t0 t1 t2 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
               F (wz VP_V) fc None m (seg_rom asegs))
    (MS (bregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
        F (wz VP_S) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA IN GH Hsk MI.
  unfold VP_S, VP_V in *. unfold gz_head in GH. rewrite Hsk in GH.
  do 5 zstep. first [if_lit | br K0].
  zstep.
  zstep. first [if_lit | if_true].
  apply evt_done. do 2 eexists. reflexivity.
Qed.

(** gz_zero returned 0: to the inlined vacate. *)
Lemma vp_w5s : forall (usp : Z)
    (rr gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv asegs m ->
  evt asegs (fun ms' => exists a1' : word,
      ms' = MS (bregs rr usp gp tp t0 t1 t2 (wz 0) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
               F (wz VP_V) fc None m (seg_rom asegs))
    (MS (bregs rr usp gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
        F (wz VP_RZ) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros MI.
  unfold VP_RZ, VP_V in *.
  do 2 zstep. first [if_lit | if_false].
  apply evt_done. eexists. reflexivity.
Qed.

(** gz_comp's entry and its return (the inlined vacate); the error test after the vacate; the formatting. *)
Definition VP_GC : Z := 0x8b090.
Definition VP_RC : Z := 0x8a258.
Definition VP_E : Z := 0x8a2e0.
Definition VP_F : Z := 0x8a354.

(** The frame with its third spill slot written (s8, at 16), and with all three (a6 at 0, a5 at 8, s8 at 16). *)
Definition vp_frame1 (j0 j1 : list byte) (w16 : word) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra : word) : list cell :=
  [CB 8 j0; CB 8 j1; C8 w16; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0;
   C8 ra].
Definition vp_frameS (w0 w8 w16 : word) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra : word) : list cell :=
  [C8 w0; C8 w8; C8 w16; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0;
   C8 ra].

Lemma vp_frame1_frame : forall (m : mem) a j0 j1 w16 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra,
  rw_cells asegs m a (vp_frame1 j0 j1 w16 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  rw_cells asegs m a (vp_frame j0 j1 (le8 w16) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra).
Proof.
  intros m a j0 j1 w16 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra H.
  pose proof H as [[Hwf _] _]. unfold vp_frame1 in Hwf. cbn [cells_wf cell_wf] in Hwf.
  apply (rw_cells_recast m a _ _ H).
  - unfold vp_frame. cbn [cells_wf cell_wf]. repeat split; first [reflexivity | tauto].
  - reflexivity.
Qed.

Lemma vp_frameS_frame : forall (m : mem) a w0 w8 w16 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra,
  rw_cells asegs m a (vp_frameS w0 w8 w16 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  rw_cells asegs m a (vp_frame (le8 w0) (le8 w8) (le8 w16) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra).
Proof.
  intros m a w0 w8 w16 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra H.
  apply (rw_cells_recast m a _ _ H).
  - unfold vp_frame. cbn [cells_wf cell_wf]. repeat split; reflexivity.
  - reflexivity.
Qed.

(** The registers at the error test [VP_E] and on: also s4 = 1, s6 = &next_in, s7 = &in, a5 = &avail_in, a6 =
    next_in's shadow. *)
Local Notation fregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a7 s2 s3 s11 t3 t4 t5 t6 :=
  (mkR rr (wz (usp + -128)) gp tp t0 t1 t2 (wz (A + 120)) (wz A) a0 a1 a2 a3 a4 (wz (A + 144))
       (wz ((A + 136) ≫ 3 + SHB)) a7 s2 s3 (wz 1) (wz (A + 40)) (wz (A + 136)) (wz (A + 48))
       (wz ((A + 120) ≫ 3 + SHB)) (wz SHB) (wz ((A + 40) ≫ 3 + SHB)) s11 t3 t4 t5 t6).

(** The inlined vacate, [next_in] NULL (right after gz_init): nothing to vacate; to the error test. *)
Lemma vp_w6z : forall (Σ : rts RT) (usp nxt mode size inp outp err ai ti no ao to : Z) (zp1 zp2 : list byte)
    (rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m A (head nxt mode size inp outp err) ->
  rw_cells asegs m (A + 136) (zs_head 0 ai ti no ao to zp1 zp2) -> mem_inv asegs m ->
  evt asegs (fun ms' => exists a0' : word,
      ms' = MS (fregs rr usp gp tp t0 t1 t2 a0' a1 a2 a3 a4 a7 s2 s3 s11 t3 t4 t5 t6)
               F (wz VP_E) fc None m (seg_rom asegs))
    (MS (bregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
        F (wz VP_V) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA IN GH ZP MI.
  unfold VP_V, VP_E in *. unfold gz_head in GH. unfold zs_head in ZP.
  do 5 zstep. first [if_lit | br K0].
  do 5 zstep. first [if_lit | if_true].
  do 2 zstep. first [if_lit | br K2].
  apply evt_done. eexists. reflexivity.
Qed.

(** The inlined vacate, the input within the first half ([next_in + avail_in <= in + size]): to the error test
    (s8 spilled and back). *)
Lemma vp_w6n : forall (Σ : rts RT) (usp lo nxt mode size inp outp err ni ai ti no ao to : Z) (zp1 zp2 j0 j1 j2 : list byte)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11
     t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -128) (vp_frame j0 j1 j2 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  lo <= usp - 128 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells asegs m A (head nxt mode size inp outp err) ->
  rw_cells asegs m (A + 136) (zs_head ni ai ti no ao to zp1 zp2) ->
  0 < ni < 2 ^ 63 -> 0 <= ai < 2 ^ 32 -> 0 <= size < 2 ^ 31 -> 0 <= inp < 2 ^ 63 -> ni + ai <= inp + size ->
  mem_inv asegs m ->
  evt asegs (fun ms' => exists (m' : mem) (a0' a1' a2' a3' s11' : word),
      ms' = MS (fregs rr usp gp tp t0 t1 t2 a0' a1' a2' a3' a4 a7 s2 s3 s11' t3 t4 t5 t6)
               F (wz VP_E) fc None m' (seg_rom asegs)
      /\ rw_cells asegs m' (usp + -128)
           (vp_frame1 j0 j1 (wz ((A + 120) ≫ 3 + SHB)) cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra)
      /\ rw_cells asegs m' A (head nxt mode size inp outp err)
      /\ rw_cells asegs m' (A + 136) (zs_head ni ai ti no ao to zp1 zp2)
      /\ munch [(usp + -128, usp + -104)] m m' /\ wmono asegs m m' /\ mem_inv asegs m')
    (MS (bregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
        F (wz VP_V) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR LO SPH LOS HAlo GH ZP Hni Hai Hsz Hinp Hle MI.
  unfold VP_V, VP_E, vp_frame in *. unfold gz_head in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(usp + -128, usp + -104)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(usp + -128, usp + -104)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  do 5 zstep. first [if_lit | br K0].
  do 5 zstep. brf K1; [exfalso; clear - K1 Hni; Z.div_mod_to_equations; lia|].
  lstep.
  do 4 zstep. first [if_lit | br K2].
  do 4 zstep. first [if_lit | br K3].
  zstep. rewrite (gv_zx32 ai) by lia.
  do 3 zstep. first [if_lit | br K4].
  zstep. rewrite (gv_zx32 size) by lia.
  do 3 zstep.
  brf K5; [| exfalso; clear - K5 Hni Hai Hsz Hinp Hle; Z.div_mod_to_equations; lia].
  zstep.
  do 2 zstep. first [if_lit | br K6].
  apply evt_done. do 6 eexists. split; [reflexivity|].
  split; [unfold vp_frame1; exact FR|]. split; [exact GH|]. split; [exact ZP|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** The inlined vacate, the input past the first half: a6, a5 and s8 spilled, to gz_comp(state, Z_NO_FLUSH), its
    return at [VP_RC] (s8 = avail_in's shadow, s11 = in's). *)
Lemma vp_w6c : forall (Σ : rts RT) (usp lo nxt mode size inp outp err ni ai ti no ao to : Z) (zp1 zp2 j0 j1 j2 : list byte)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11
     t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -128) (vp_frame j0 j1 j2 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  lo <= usp - 128 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells asegs m A (head nxt mode size inp outp err) ->
  rw_cells asegs m (A + 136) (zs_head ni ai ti no ao to zp1 zp2) ->
  0 < ni < 2 ^ 63 -> 0 <= ai < 2 ^ 32 -> 0 <= size < 2 ^ 31 -> 0 <= inp < 2 ^ 63 -> inp + size < ni + ai ->
  mem_inv asegs m ->
  evt asegs (fun ms' => exists (m' : mem) (a2' a3' : word),
      ms' = MS (mkR (wz VP_RC) (wz (usp + -128)) gp tp t0 t1 t2 (wz (A + 120)) (wz A) (wz A) (wz 0) a2' a3' a4
                    (wz (A + 144)) (wz ((A + 136) ≫ 3 + SHB)) a7 s2 s3 (wz 1) (wz (A + 40)) (wz (A + 136))
                    (wz (A + 48)) (wz ((A + 144) ≫ 3 + SHB)) (wz SHB) (wz ((A + 40) ≫ 3 + SHB))
                    (wz ((A + 48) ≫ 3 + SHB)) t3 t4 t5 t6)
               F (wz VP_GC) fc None m' (seg_rom asegs)
      /\ rw_cells asegs m' (usp + -128)
           (vp_frameS (wz ((A + 136) ≫ 3 + SHB)) (wz (A + 144)) (wz ((A + 120) ≫ 3 + SHB))
                      cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra)
      /\ rw_cells asegs m' A (head nxt mode size inp outp err)
      /\ rw_cells asegs m' (A + 136) (zs_head ni ai ti no ao to zp1 zp2)
      /\ munch [(usp + -128, usp + -104)] m m' /\ wmono asegs m m' /\ mem_inv asegs m')
    (MS (bregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
        F (wz VP_V) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR LO SPH LOS HAlo GH ZP Hni Hai Hsz Hinp Hlt MI.
  unfold VP_V, VP_GC, VP_RC, vp_frame in *. unfold gz_head in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(usp + -128, usp + -104)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(usp + -128, usp + -104)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  do 5 zstep. first [if_lit | br K0].
  do 5 zstep. brf K1; [exfalso; clear - K1 Hni; Z.div_mod_to_equations; lia|].
  lstep.
  do 4 zstep. first [if_lit | br K2].
  do 4 zstep. first [if_lit | br K3].
  zstep. rewrite (gv_zx32 ai) by lia.
  do 3 zstep. first [if_lit | br K4].
  zstep. rewrite (gv_zx32 size) by lia.
  do 3 zstep.
  brf K5; [exfalso; clear - K5 Hni Hai Hsz Hinp Hlt; Z.div_mod_to_equations; lia|].
  do 2 lstep.
  do 3 zstep.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [unfold vp_frameS; exact FR|]. split; [exact GH|]. split; [exact ZP|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** gz_comp returned, nothing left ([avail_in = 0]): [next_in = in]; a5, a6 and s8 back; to the error test. *)
Lemma vp_w7 : forall (Σ : rts RT) (usp lo nxt mode size inp outp err ni ti no ao to : Z) (zp1 zp2 : list byte)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 t3 t4 t5 t6 : word)
    F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -128)
    (vp_frameS (wz ((A + 136) ≫ 3 + SHB)) (wz (A + 144)) (wz ((A + 120) ≫ 3 + SHB))
               cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  lo <= usp - 128 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells asegs m A (head nxt mode size inp outp err) ->
  rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to zp1 zp2) -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (m' : mem) (a0' a1' a2' : word),
      ms' = MS (fregs (wz VP_RC) usp gp tp t0 t1 t2 a0' a1' a2' a3 a4 a7 s2 s3 (wz ((A + 48) ≫ 3 + SHB)) t3 t4 t5 t6)
               F (wz VP_E) fc None m' (seg_rom asegs)
      /\ rw_cells asegs m' (usp + -128)
           (vp_frameS (wz ((A + 136) ≫ 3 + SHB)) (wz (A + 144)) (wz ((A + 120) ≫ 3 + SHB))
                      cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra)
      /\ rw_cells asegs m' A (head nxt mode size inp outp err)
      /\ rw_cells asegs m' (A + 136) (zs_head inp 0 ti no ao to zp1 zp2)
      /\ munch [(A + 136, A + 144)] m m' /\ wmono asegs m m' /\ mem_inv asegs m')
    (MS (mkR (wz VP_RC) (wz (usp + -128)) gp tp t0 t1 t2 (wz (A + 120)) (wz A) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz 1)
             (wz (A + 40)) (wz (A + 136)) (wz (A + 48)) (wz ((A + 144) ≫ 3 + SHB)) (wz SHB)
             (wz ((A + 40) ≫ 3 + SHB)) (wz ((A + 48) ≫ 3 + SHB)) t3 t4 t5 t6)
        F (wz VP_RC) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR LO SPH LOS HAlo GH ZP MI.
  unfold VP_RC, VP_E, vp_frameS in *. unfold gz_head in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(A + 136, A + 144)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A + 136, A + 144)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  do 2 zstep. first [if_lit | br K0].
  do 4 zstep. first [if_lit | br K1].
  zstep. rewrite ?gv_zx32 by lia.
  do 2 zstep. first [if_lit | if_true].
  do 2 zstep. first [if_lit | br K2].
  ls.
  zstep.
  do 2 zstep. first [if_lit | if_true].
  apply evt_done. do 4 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact GH|]. split; [exact ZP|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** The error test after the vacate: no error, or an error with EAGAIN pending: to the formatting. *)
Lemma vp_w8f : forall (Σ : rts RT) (usp nxt mode size inp outp err again : Z)
    (rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a7 s2 s3 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m A (head nxt mode size inp outp err) -> - 2 ^ 31 <= err < 2 ^ 31 ->
  length pad0 = 16%nat -> length pad1 = 4%nat ->
  firstn 4 (skipn 8 pad0) = le4 (wz again) -> - 2 ^ 31 <= again < 2 ^ 31 ->
  (err = 0 \/ again <> 0) -> mem_inv asegs m ->
  evt asegs (fun ms' => exists a0' a1' a2' : word,
      ms' = MS (fregs rr usp gp tp t0 t1 t2 a0' a1' a2' a3 a4 a7 s2 s3 s11 t3 t4 t5 t6)
               F (wz VP_F) fc None m (seg_rom asegs))
    (MS (fregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a7 s2 s3 s11 t3 t4 t5 t6) F (wz VP_E) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA IN GH He LP0 LP1 HAG Hag HN MI.
  unfold VP_E, VP_F in *.
  pose proof (vp_hd_again m nxt mode size inp outp err again LP0 LP1 HAG GH) as GH'. clear GH. unfold vp_hd_ag in GH'.
  zstep. rewrite sx32_wz by lia.
  destruct (Z.eq_dec err 0) as [E0|EN].
  - subst err. zstep. first [if_lit | if_true].
    apply evt_done. do 3 eexists. reflexivity.
  - zstep. brf K4.
    1: (exfalso; apply EN; destruct (Z_lt_le_dec err 0) as [Hn|Hp];
        [replace (err mod 2 ^ 64) with (err + 2 ^ 64) in K4 by (apply Z.mod_unique with (-1); lia); lia
        | rewrite Z.mod_small in K4 by lia; lia]).
    destruct HN as [HN|HN]; [exfalso; exact (EN HN)|].
    zstep. first [if_lit | if_true].
    do 5 zstep. first [if_lit | br K5].
    zstep. rewrite sx32_wz by lia.
    zstep. brf K6.
    1: (exfalso; apply HN; destruct (Z_lt_le_dec again 0) as [Hn|Hp];
        [replace (again mod 2 ^ 64) with (again + 2 ^ 64) in K6 by (apply Z.mod_unique with (-1); lia); lia
        | rewrite Z.mod_small in K6 by lia; lia]).
    apply evt_done. do 3 eexists. reflexivity.
Qed.

(** The error test after the vacate: an error and no EAGAIN pending: the handle's err, to the epilogue. *)
Lemma vp_w8x : forall (Σ : rts RT) (usp nxt mode size inp outp err : Z)
    (rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a7 s2 s3 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m A (head nxt mode size inp outp err) -> - 2 ^ 31 <= err < 2 ^ 31 ->
  length pad0 = 16%nat -> length pad1 = 4%nat ->
  firstn 4 (skipn 8 pad0) = le4 (wz 0) -> err <> 0 -> mem_inv asegs m ->
  evt asegs (fun ms' => exists a1' a2' : word,
      ms' = MS (fregs rr usp gp tp t0 t1 t2 (wz err) a1' a2' a3 a4 a7 s2 s3 s11 t3 t4 t5 t6)
               F (wz VP_EP) fc None m (seg_rom asegs))
    (MS (fregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a7 s2 s3 s11 t3 t4 t5 t6) F (wz VP_E) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA IN GH He LP0 LP1 HAG EN MI.
  unfold VP_E, VP_EP in *.
  pose proof (vp_hd_again m nxt mode size inp outp err 0 LP0 LP1 HAG GH) as GH'. clear GH. unfold vp_hd_ag in GH'.
  zstep. rewrite sx32_wz by lia.
  zstep. brf K4.
  1: (exfalso; apply EN; destruct (Z_lt_le_dec err 0) as [Hn|Hp];
      [replace (err mod 2 ^ 64) with (err + 2 ^ 64) in K4 by (apply Z.mod_unique with (-1); lia); lia
      | rewrite Z.mod_small in K4 by lia; lia]).
  zstep. first [if_lit | if_true].
  do 5 zstep. first [if_lit | br K5].
  zstep. rewrite ?sx32_wz by lia.
  zstep. first [if_lit | if_true].
  apply evt_done. do 2 eexists. reflexivity.
Qed.

(** The formatting from [VP_N] on (next_in set); vsnprintf's entry and return; the accepted text; gz_vacate's
    entry and return. *)
Definition VP_N : Z := 0x8a38c.
Definition VP_VSN : Z := 0x471bc.
Definition VP_RV : Z := 0x8a3f4.
Definition VP_A : Z := 0x8a4c8.
Definition VP_VAC : Z := 0x8ab9c.
Definition VP_RVA : Z := 0x8a508.

(** The registers at [VP_N]: [fregs] with avail_in in a0 and avail_in's shadow in s11. *)
Local Notation nregs rr usp gp tp t0 t1 t2 ai a1 a2 a3 a4 a7 s2 s3 t3 t4 t5 t6 :=
  (mkR rr (wz (usp + -128)) gp tp t0 t1 t2 (wz (A + 120)) (wz A) (wz ai) a1 a2 a3 a4 (wz (A + 144))
       (wz ((A + 136) ≫ 3 + SHB)) a7 s2 s3 (wz 1) (wz (A + 40)) (wz (A + 136)) (wz (A + 48))
       (wz ((A + 120) ≫ 3 + SHB)) (wz SHB) (wz ((A + 40) ≫ 3 + SHB)) (wz ((A + 144) ≫ 3 + SHB)) t3 t4 t5 t6).

(** The formatting, nothing pending ([avail_in = 0]): [next_in = in]; to [VP_N]. *)
Lemma vp_w9z : forall (Σ : rts RT) (usp lo nxt mode size inp outp err ni ti no ao to : Z) (zp1 zp2 : list byte)
    (rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a7 s2 s3 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m A (head nxt mode size inp outp err) ->
  rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to zp1 zp2) -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (m' : mem) (a1' : word),
      ms' = MS (nregs rr usp gp tp t0 t1 t2 0 a1' a2 a3 a4 a7 s2 s3 t3 t4 t5 t6)
               F (wz VP_N) fc None m' (seg_rom asegs)
      /\ rw_cells asegs m' A (head nxt mode size inp outp err)
      /\ rw_cells asegs m' (A + 136) (zs_head inp 0 ti no ao to zp1 zp2)
      /\ munch [(A + 136, A + 144)] m m' /\ wmono asegs m m' /\ mem_inv asegs m')
    (MS (fregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a7 s2 s3 s11 t3 t4 t5 t6) F (wz VP_F) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN GH ZP MI.
  unfold VP_F, VP_N in *. unfold gz_head in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(A + 136, A + 144)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A + 136, A + 144)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  do 4 zstep. first [if_lit | br K0].
  zstep. rewrite ?gv_zx32 by lia.
  zstep. first [if_lit | if_false].
  do 4 zstep. first [if_lit | br K1].
  do 2 zstep. first [if_lit | br K2].
  zstep. ls.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact GH|]. split; [exact ZP|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** The formatting, input pending ([avail_in <> 0]): to [VP_N]. *)
Lemma vp_w9p : forall (Σ : rts RT) (usp nxt mode size inp outp err ni ai ti no ao to : Z) (zp1 zp2 : list byte)
    (rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a7 s2 s3 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m A (head nxt mode size inp outp err) ->
  rw_cells asegs m (A + 136) (zs_head ni ai ti no ao to zp1 zp2) -> 0 < ai < 2 ^ 32 -> mem_inv asegs m ->
  evt asegs (fun ms' =>
      ms' = MS (nregs rr usp gp tp t0 t1 t2 ai a1 a2 a3 a4 a7 s2 s3 t3 t4 t5 t6)
               F (wz VP_N) fc None m (seg_rom asegs))
    (MS (fregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a7 s2 s3 s11 t3 t4 t5 t6) F (wz VP_F) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA IN GH ZP Hai MI.
  unfold VP_F, VP_N in *. unfold gz_head in GH. unfold zs_head in ZP.
  do 4 zstep. first [if_lit | br K0].
  zstep. rewrite (gv_zx32 ai) by lia.
  zstep. brf K1; [| exfalso; clear - K1 Hai; Z.div_mod_to_equations; lia].
  apply evt_done. reflexivity.
Qed.

(** The registers at vsnprintf's return: s6 = next, s7 = &avail_in, s11 = its shadow. *)
Local Notation rregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 t3 t4 t5 t6 :=
  (mkR rr (wz (usp + -128)) gp tp t0 t1 t2 (wz (A + 120)) (wz A) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz 1) (wz (A + 40)) s6
       (wz (A + 144)) (wz ((A + 120) ≫ 3 + SHB)) (wz SHB) (wz ((A + 40) ≫ 3 + SHB)) (wz ((A + 144) ≫ 3 + SHB))
       t3 t4 t5 t6).

(** vsnprintf returned 0: the epilogue, 0 in a0. *)
Lemma vp_w10z : forall (usp : Z) (rr gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv asegs m ->
  evt asegs (fun ms' => ms' = MS (rregs rr usp gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 t3 t4 t5 t6)
                              F (wz VP_EP) fc None m (seg_rom asegs))
    (MS (rregs rr usp gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 t3 t4 t5 t6) F (wz VP_RV) fc None m
        (seg_rom asegs)).
Proof.
  intros until m. intros MI. unfold VP_RV, VP_EP.
  zstep. first [if_lit | if_true].
  apply evt_done. reflexivity.
Qed.

(** The text did not fit (len >= size): the epilogue, 0 in a0. *)
Lemma vp_w10b : forall (Σ : rts RT) (usp nxt mode size inp outp err len : Z)
    (rr gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m A (head nxt mode size inp outp err) ->
  0 < len < 2 ^ 31 -> 0 < size < 2 ^ 31 -> size <= len -> mem_inv asegs m ->
  evt asegs (fun ms' => exists a1' : word,
      ms' = MS (rregs rr usp gp tp t0 t1 t2 (wz 0) a1' a2 a3 a4 a5 a6 a7 s2 s3 s6 t3 t4 t5 t6)
               F (wz VP_EP) fc None m (seg_rom asegs))
    (MS (rregs rr usp gp tp t0 t1 t2 (wz len) a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 t3 t4 t5 t6) F (wz VP_RV) fc None m
        (seg_rom asegs)).
Proof.
  intros until m. intros HA IN GH Hlen Hsz Hle MI.
  unfold VP_RV, VP_EP. unfold gz_head in GH.
  zstep. brf K0; [exfalso; clear - K0 Hlen; Z.div_mod_to_equations; lia|].
  do 2 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K2; [| exfalso; clear - K2 Hlen Hsz Hle; Z.div_mod_to_equations; lia].
  do 2 zstep.
  apply evt_done. eexists. reflexivity.
Qed.

(** The text fit (0 < len < size) and next[size - 1] is 0: to [VP_A], s6 = the byte's address.  The byte's shadow
    is 0, or a partial granule covering it (the slow check passes) (the 1.3.1 tail's [tw_go]). *)
Lemma vp_w10a : forall (Σ : rts RT) (usp nxt mode size inp outp err nx len Ab : Z) (b : byte)
    (rr gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m A (head nxt mode size inp outp err) ->
  0 < len < 2 ^ 31 -> 0 < size < 2 ^ 31 -> len < size ->
  Ab = nx + (size - 1) -> 0 <= nx -> Ab < 2 ^ 47 ->
  bytes_at asegs m (Ab ≫ 3 + SHB) [b] -> sh_ok b Ab -> rw_cells asegs m Ab [C1 (Z_to_bv 8 0)] -> mem_inv asegs m ->
  evt asegs (fun ms' => exists a1' a2' : word,
      ms' = MS (rregs rr usp gp tp t0 t1 t2 (wz len) a1' a2' a3 a4 a5 a6 a7 s2 s3 (wz Ab) t3 t4 t5 t6)
               F (wz VP_A) fc None m (seg_rom asegs))
    (MS (rregs rr usp gp tp t0 t1 t2 (wz len) a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz nx) t3 t4 t5 t6) F (wz VP_RV) fc None m
        (seg_rom asegs)).
Proof.
  intros until m. intros HA IN GH Hlen Hsz Hlt EAb Hnx HAb HB SB RB MI.
  unfold VP_RV, VP_A. unfold gz_head in GH.
  zstep. brf K0; [exfalso; clear - K0 Hlen; Z.div_mod_to_equations; lia|].
  do 2 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K2; [exfalso; clear - K2 Hlen Hsz Hlt; Z.div_mod_to_equations; lia|].
  do 4 zstep.
  try rewrite (Z.mod_small (size + -1) 18446744073709551616) by lia.
  try rewrite (Z.mod_small (size + -1) 4294967296) by lia.
  replace (nx + (size + -1)) with Ab by lia.
  assert (LND : Z.land Ab 7 = Ab mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound Ab 8 ltac:(lia)) as NM.
  pose proof (bytes_at_ov_read asegs _ _ _ 0 1 HB ltac:(cbn; lia)) as RDb.
  rewrite Z.add_0_r in RDb. cbn [firstn skipn] in RDb.
  do 2 zstep.
  destruct SB as [Sb0 | (Sb1 & Sb2)].
  - assert (Eb : b = Z_to_bv 8 0) by (apply bv_eq; rewrite Sb0; reflexivity). subst b.
    zstep. zstep. first [if_lit | br K3].
    zstep. zstep. first [if_lit | br K4].
    apply evt_done. do 2 eexists. reflexivity.
  - assert (Es : sxb b = wz (bv_unsigned b))
      by (unfold sxb, bv_signed, bv_swrap, bv_wrap; change (bv_half_modulus 8) with 128;
          change (bv_modulus 8) with 256; f_equal; rewrite Z.mod_small by lia; lia).
    zstep. zstep. rewrite Es. br K3. zstep. rewrite ?LND. zstep. brf K4;
      [| rewrite !signed_wz in K4 by lia; exfalso; lia].
    zstep. zstep. first [if_lit | br K5].
    apply evt_done. do 2 eexists. reflexivity.
Qed.

(** gz_vacate returned (the flag false): no error, or an error with EAGAIN pending: the epilogue, len in a0. *)
Lemma vp_w12l : forall (Σ : rts RT) (usp nxt mode size inp outp err again len : Z)
    (rr gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m A (head nxt mode size inp outp err) -> - 2 ^ 31 <= err < 2 ^ 31 ->
  length pad0 = 16%nat -> length pad1 = 4%nat ->
  firstn 4 (skipn 8 pad0) = le4 (wz again) -> - 2 ^ 31 <= again < 2 ^ 31 ->
  (err = 0 \/ again <> 0) -> mem_inv asegs m ->
  evt asegs (fun ms' => exists a1' a2' : word,
      ms' = MS (eregs rr usp gp tp t0 t1 t2 (wz len) a1' a2' a3 a4 a5 a6 a7 s2 (wz len) s4 s5 s6 s7 s10 s11 t3 t4 t5 t6)
               F (wz VP_EP) fc None m (seg_rom asegs))
    (MS (eregs rr usp gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 (wz len) s4 s5 s6 s7 s10 s11 t3 t4 t5 t6)
        F (wz VP_RVA) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA IN GH He LP0 LP1 HAG Hag HN MI.
  unfold VP_RVA, VP_EP in *.
  pose proof (vp_hd_again m nxt mode size inp outp err again LP0 LP1 HAG GH) as GH'. clear GH. unfold vp_hd_ag in GH'.
  zstep. first [if_lit | if_true].
  do 2 zstep. first [if_lit | br K0].
  zstep. rewrite sx32_wz by lia.
  destruct (Z.eq_dec err 0) as [E0|EN].
  - subst err. zstep. first [if_lit | if_true].
    do 2 zstep.
    apply evt_done. do 2 eexists. reflexivity.
  - zstep. brf K4.
    1: (exfalso; apply EN; destruct (Z_lt_le_dec err 0) as [Hn|Hp];
        [replace (err mod 2 ^ 64) with (err + 2 ^ 64) in K4 by (apply Z.mod_unique with (-1); lia); lia
        | rewrite Z.mod_small in K4 by lia; lia]).
    destruct HN as [HN|HN]; [exfalso; exact (EN HN)|].
    do 5 zstep. first [if_lit | br K5].
    zstep. rewrite sx32_wz by lia.
    zstep. brf K6.
    1: (exfalso; apply HN; destruct (Z_lt_le_dec again 0) as [Hn|Hp];
        [replace (again mod 2 ^ 64) with (again + 2 ^ 64) in K6 by (apply Z.mod_unique with (-1); lia); lia
        | rewrite Z.mod_small in K6 by lia; lia]).
    do 2 zstep.
    apply evt_done. do 2 eexists. reflexivity.
Qed.

(** gz_vacate returned (the flag false): an error and no EAGAIN pending: the epilogue, the handle's err in a0. *)
Lemma vp_w12x : forall (Σ : rts RT) (usp nxt mode size inp outp err len : Z)
    (rr gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m A (head nxt mode size inp outp err) -> - 2 ^ 31 <= err < 2 ^ 31 ->
  length pad0 = 16%nat -> length pad1 = 4%nat ->
  firstn 4 (skipn 8 pad0) = le4 (wz 0) -> err <> 0 -> mem_inv asegs m ->
  evt asegs (fun ms' => exists a1' a2' : word,
      ms' = MS (eregs rr usp gp tp t0 t1 t2 (wz err) a1' a2' a3 a4 a5 a6 a7 s2 (wz len) s4 s5 s6 s7 s10 s11 t3 t4 t5 t6)
               F (wz VP_EP) fc None m (seg_rom asegs))
    (MS (eregs rr usp gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 (wz len) s4 s5 s6 s7 s10 s11 t3 t4 t5 t6)
        F (wz VP_RVA) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA IN GH He LP0 LP1 HAG EN MI.
  unfold VP_RVA, VP_EP in *.
  pose proof (vp_hd_again m nxt mode size inp outp err 0 LP0 LP1 HAG GH) as GH'. clear GH. unfold vp_hd_ag in GH'.
  zstep. first [if_lit | if_true].
  do 2 zstep. first [if_lit | br K0].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K4.
  1: (exfalso; apply EN; destruct (Z_lt_le_dec err 0) as [Hn|Hp];
      [replace (err mod 2 ^ 64) with (err + 2 ^ 64) in K4 by (apply Z.mod_unique with (-1); lia); lia
      | rewrite Z.mod_small in K4 by lia; lia]).
  do 5 zstep. first [if_lit | br K5].
  zstep. rewrite ?sx32_wz by lia.
  zstep. first [if_lit | if_true].
  apply evt_done. do 2 eexists. reflexivity.
Qed.

(** From [VP_N]: next = next_in + avail_in, next[size - 1] = 0 (the byte lies in [in], a live chunk [(Bi, N)]; its
    shadow is 0, or a partial granule covering it), to vsnprintf(next, size, format, va), its return at [VP_RV]. *)
Lemma vp_w9v : forall (Σ : rts RT) (usp lo nxt mode size inp outp err ni ai ti no ao to Bi N Ab : Z) (zp1 zp2 : list byte)
    (b bo : byte) (rr gp tp t0 t1 t2 a1 a2 a3 a4 a7 s2 s3 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) -> In (Bi, N) (rt_live RT Σ) ->
  rw_cells asegs m A (head nxt mode size inp outp err) ->
  rw_cells asegs m (A + 136) (zs_head ni ai ti no ao to zp1 zp2) ->
  0 < size < 2 ^ 31 -> 0 <= ai < 2 ^ 32 -> 0 <= ni -> Ab = ni + ai + (size - 1) -> Ab < 2 ^ 47 ->
  Bi <= Ab < Bi + N ->
  bytes_at asegs m (Ab ≫ 3 + SHB) [b] -> sh_ok b Ab -> rw_cells asegs m Ab [C1 bo] ->
  (Ab + 1 <= A \/ A + 248 <= Ab) -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (m' : mem),
      ms' = MS (rregs (wz VP_RV) usp gp tp t0 t1 t2 (wz (ni + ai)) (wz size) s3 s2 a4 (wz (A + 144))
                      (wz ((A + 136) ≫ 3 + SHB)) a7 s2 s3 (wz (ni + ai)) t3 t4 t5 t6)
               F (wz VP_VSN) fc None m' (seg_rom asegs)
      /\ rw_cells asegs m' A (head nxt mode size inp outp err)
      /\ rw_cells asegs m' (A + 136) (zs_head ni ai ti no ao to zp1 zp2)
      /\ rw_cells asegs m' Ab [C1 (Z_to_bv 8 0)]
      /\ munch [(Ab, Ab + 1)] m m' /\ wmono asegs m m' /\ mem_inv asegs m')
    (MS (nregs rr usp gp tp t0 t1 t2 ai a1 a2 a3 a4 a7 s2 s3 t3 t4 t5 t6) F (wz VP_N) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN INB GH ZP Hsz Hai Hni EAb HAb HBi HB SB RB Hsep MI.
  unfold VP_N, VP_VSN, VP_RV in *. unfold gz_head in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(Ab, Ab + 1)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(Ab, Ab + 1)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists Bi, N; split; [exact INB| lia]).
  pose proof (keep_intro _ INB) as KB. clear INB.
  do 4 zstep. first [if_lit | br K0].
  do 2 zstep. first [if_lit | br K1].
  do 3 zstep. first [if_lit | br K2].
  zstep.
  zstep. rewrite sx32_wz by lia.
  do 5 zstep.
  try rewrite (Z.mod_small (size + -1) 18446744073709551616) by lia.
  try rewrite (Z.mod_small (size + -1) 4294967296) by lia.
  replace (ni + ai + (size + -1)) with Ab by lia.
  assert (LND : Z.land Ab 7 = Ab mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound Ab 8 ltac:(lia)) as NM.
  pose proof (bytes_at_ov_read asegs _ _ _ 0 1 HB ltac:(cbn; lia)) as RDb.
  rewrite Z.add_0_r in RDb. cbn [firstn skipn] in RDb.
  do 2 zstep.
  destruct SB as [Sb0 | (Sb1 & Sb2)];
    [ assert (Eb : b = Z_to_bv 8 0) by (apply bv_eq; rewrite Sb0; reflexivity); subst b;
      zstep; zstep; first [if_lit | br K3]
    | assert (Es : sxb b = wz (bv_unsigned b))
        by (unfold sxb, bv_signed, bv_swrap, bv_wrap; change (bv_half_modulus 8) with 128;
            change (bv_modulus 8) with 256; f_equal; rewrite Z.mod_small by lia; lia);
      zstep; zstep; rewrite Es; br K3; zstep; rewrite ?LND; zstep; brf K4;
      [ | rewrite !signed_wz in K4 by lia; exfalso; lia ] ].
  all: ls.
  all: zstep; rewrite (gv_zx32 size) by lia.
  all: do 4 zstep.
  all: apply evt_done; eexists; split; [reflexivity|].
  all: split; [exact GH|]; split; [exact ZP|]; split; [exact RB|]; split; [exact MU|]; split; [exact WM| exact MI].
Qed.

(** From [VP_A] (the text accepted): avail_in += len, x.pos += len, to gz_vacate(state), its return at [VP_RVA]
    (s3 = len; s2 = &x.pos, s4 its shadow). *)
Lemma vp_w11 : forall (Σ : rts RT) (usp lo nxt mode size inp outp err ni ai ti no ao to len : Z) (zp1 zp2 : list byte)
    (rr gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m A (head nxt mode size inp outp err) ->
  rw_cells asegs m (A + 136) (zs_head ni ai ti no ao to zp1 zp2) ->
  0 < len < 2 ^ 31 -> 0 <= ai < 2 ^ 31 -> - 2 ^ 62 <= pos -> pos + len <= 2 ^ 62 -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (m' : mem) (a1' : word),
      ms' = MS (eregs (wz VP_RVA) usp gp tp t0 t1 t2 (wz A) a1' a2 a3 a4 a5 a6 a7 (wz (A + 16)) (wz len)
                      (wz ((A + 16) ≫ 3 + SHB)) (wz (A + 40)) s6 (wz (A + 144)) (wz ((A + 40) ≫ 3 + SHB))
                      (wz ((A + 144) ≫ 3 + SHB)) t3 t4 t5 t6)
               F (wz VP_VAC) fc None m' (seg_rom asegs)
      /\ rw_cells asegs m' A (gz_head have nxt (pos + len) mode fd path size want inp outp direct how start eof past
                                     level strategy reset skip seek err msg pad0 pad1)
      /\ rw_cells asegs m' (A + 136) (zs_head ni (ai + len) ti no ao to zp1 zp2)
      /\ munch [(A, A + 184)] m m' /\ wmono asegs m m' /\ mem_inv asegs m')
    (MS (rregs rr usp gp tp t0 t1 t2 (wz len) a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 t3 t4 t5 t6) F (wz VP_A) fc None m
        (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN GH ZP Hlen Hai Hp0 Hp1 MI.
  unfold VP_A, VP_VAC, VP_RVA in *. unfold gz_head in GH |- *. unfold zs_head in ZP |- *.
  pose proof (munch_refl [(A, A + 184)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 184)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  do 2 zstep. first [if_lit | br K0].
  zstep. rewrite sx32_wz by lia.
  do 3 zstep.
  ls.
  do 3 zstep. first [if_lit | br K1].
  do 3 zstep.
  ls.
  do 2 zstep.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption| eassumption].
Qed.

End VWalks.

Section VNull.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** From the entry with a NULL handle: the frame, [beqz s1], to the epilogue with Z_STREAM_ERROR (-2) in a0. *)
Lemma vp_w0null : forall (Σ : rts RT) (usp lo : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  stk asegs m lo usp -> lo <= usp - 128 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (m' : mem) (j0 j1 j2 : list byte)
                               (r0 t0' t1' t2' x0 x1 b1 b2 b3 b4 b5 b6 b7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3' t4' t5' t6' : word),
      ms' = MS (mkR r0 (wz (usp + -128)) gp tp t0' t1' t2' x0 x1 (wz (-2)) b1 b2 b3 b4 b5 b6 b7 x2 x3 x4 x5 x6 x7 x8 x9
                    x10 x11 t3' t4' t5' t6')
               F (wz VP_EP) fc None m' (seg_rom asegs)
      /\ rw_cells asegs m' (usp + -128) (vp_frame j0 j1 j2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)
      /\ stk asegs m' lo (usp + -128)
      /\ munch [(usp - 128, usp)] m m' /\ wmono asegs m m' /\ mem_inv asegs m')
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc VP m).
Proof.
  intros until m. intros HA LOW ST LO SPH LOS MI.
  unfold entry_st, VP, VP_EP in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 128, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 128, usp)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 128%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 128 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 14 lstep.
  do 3 zstep. first [if_lit | if_true].
  apply evt_done; do 31 eexists; split; [reflexivity|].
  split; [unfold vp_frame; exact FR|]. split; [exact ST|].
  split; [first [exact MU | replace (usp - 128) with (usp + -128) by lia; exact MU]|]. split; [exact WM| exact MI].
Qed.

End VNull.

(* ------------------------------------------------------------------------- *)
(* gzvprintf's contract: the exit, then the stitching                         *)
(* ------------------------------------------------------------------------- *)

(** 1.4: the head's pad0 bytes at offset 8 are again's (GzAW/PGzflushA's [pad0_len_le] / [pad0_again], whose
    proofs these are). *)
Lemma vp_pad0_len_le : forall {ptr DS IS : Type} (g : gzst ptr DS IS) (pad0 : list byte),
  (length (pad0_14 g pad0) <= 16)%nat.
Proof.
  intros ptr DS IS g pad0. unfold pad0_14. rewrite !length_app, length_le4, length_firstn.
  destruct (g_mode g =? GZ_READ); [rewrite length_le4| rewrite length_firstn]; rewrite length_firstn; lia.
Qed.

Lemma vp_pad0_again : forall {ptr DS IS : Type} (g : gzst ptr DS IS) (pad0 : list byte),
  length (firstn 4 (skipn 12 (pad0_14 g pad0))) = 4%nat ->
  firstn 4 (skipn 8 (pad0_14 g pad0)) = le4 (Z_to_bv 64 (g_again g)).
Proof.
  intros ptr DS IS g pad0 H0.
  assert (H : length (pad0_14 g pad0) = 16%nat).
  { pose proof (vp_pad0_len_le g pad0). rewrite length_firstn, length_skipn in H0. lia. }
  clear H0. unfold pad0_14 in *.
  set (A1 := firstn 4 pad0) in *.
  set (M := if g_mode g =? GZ_READ then le4 (Z_to_bv 64 (g_junk g)) else firstn 4 (skipn 4 pad0)) in *.
  set (R := firstn 4 (skipn 12 pad0)) in *.
  assert (LA : (length A1 <= 4)%nat) by (unfold A1; rewrite length_firstn; lia).
  assert (LM : (length M <= 4)%nat).
  { unfold M. destruct (g_mode g =? GZ_READ); [rewrite length_le4; lia| rewrite length_firstn; lia]. }
  assert (LR : (length R <= 4)%nat) by (unfold R; rewrite length_firstn; lia).
  rewrite !length_app, length_le4 in H.
  assert (LA' : length A1 = 4%nat) by lia.
  assert (LM' : length M = 4%nat) by lia.
  try rewrite <- !app_assoc. rewrite skipn_app, skipn_all2 by lia. rewrite LA'. cbn [app].
  change (8 - 4)%nat with 4%nat. rewrite skipn_app, skipn_all2 by lia. rewrite LM'. cbn [app].
  change (4 - 4)%nat with 0%nat. rewrite skipn_O.
  rewrite firstn_app, firstn_all2 by (rewrite length_le4; lia). rewrite length_le4.
  change (4 - 4)%nat with 0%nat. rewrite firstn_O, app_nil_r. reflexivity.
Qed.

(** The model monad's bind is associative (1.4's gzvprintf binds gz_vacate, a model function the compiler inlines:
    its own gz_comp is then a call inside a bound action).  With functional extensionality the two trees are
    equal, so the refinement of one is the refinement of the other. *)
Lemma vp_bind_assoc : forall {N A B C : Type} (t : itree N A) (g : A -> itree N B) (f : B -> itree N C),
  ITree.bind N (ITree.bind N t g) f = ITree.bind N t (fun x => ITree.bind N (g x) f).
Proof.
  intros N A B C t g f. induction t as [r|n k IH|k IH]; cbn [ITree.bind].
  - reflexivity.
  - f_equal. apply functional_extensionality. intros x. apply IH.
  - f_equal. apply functional_extensionality. intros x. apply IH.
Qed.

Lemma vp_mbind_assoc : forall {St A B C : Type} (m : @M St A) (g : A -> @M St B) (f : B -> @M St C),
  mbind (mbind m g) f = mbind m (fun a => mbind (g a) f).
Proof.
  intros St A B C m g f. apply functional_extensionality. intros s. unfold mbind, ebind.
  rewrite vp_bind_assoc. apply f_equal. apply functional_extensionality. intros [|[a s']]; reflexivity.
Qed.

Section GzvprintfS.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Hypothesis Hlaws : env_laws asegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law asegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law asegs addr zri iblocks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzf := (GzContracts.gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_api := (GzContracts.res_api asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** gzvprintf's post at runtime state [Σ'] (the call's [gz_post] and [rt_after_f]). *)
Definition vp_post (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) (f : option G) (file : Z) (r : option G * Z) (s' : St) : machine_state -> Prop :=
  fun ms' => gz_post asegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               c s m lo ERRNO_IV [] (fun r0 : option G * Z => owned (fst r0))
               (fun r0 s0' m0' a0' => res_api f GzPrintf.SN_TEXT_MAX file r0 s0' m0' a0' /\ sz_keep f (fst r0)
                                      /\ errno_cellA m0') r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms').

(** The epilogue at [VP_EP] (ra, s0..s11 back; the frame popped; the return; the result already in a0), at runtime
    state [Σ'] from memory [m2], whose frame cells are the entry's (the 1.3.1 text's [vp_exit]). *)
Lemma vp_exit : forall (f : option G) (file : Z) (r : option G * Z) (Σ' : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s s2' : St) (m m2 : mem) (lo : Z)
    (r0 t0 t1 t2 x0 x1 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (j0 j1 j2 : list byte),
  env c s m (owned f) sp tp lo ->
  env c s2' m2 (owned (fst r)) (wz (bv_unsigned sp + -128)) tp lo -> tp = wz TP_A ->
  Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ')) (owned (fst r)) ->
  incl (cl_live c) (rt_live RT Σ') -> incl (cl_frames c) (rt_frames RT Σ') ->
  (length (rt_live RT Σ') <= length (cl_live c) + length (owned (fst r)))%nat ->
  frame c s s2' m m2 sp ERRNO_IV ->
  rw_cells asegs m2 (bv_unsigned sp + -128) (vp_frame j0 j1 j2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  ART RT Σ' m2 -> mem_inv asegs m2 -> stk asegs m2 lo (bv_unsigned sp + -128) ->
  res_api f GzPrintf.SN_TEXT_MAX file r s2' m2 (wz (snd r)) -> sz_keep f (fst r) -> errno_cellA m2 ->
  frm0 fc -> lo + 128 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  evt asegs (vp_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file r s2')
    (MS (mkR r0 (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 x0 x1 (wz (snd r)) a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6
             x7 x8 x9 x10 x11 t3 t4 t5 t6)
        F (wz VP_EP) fc None m2 (seg_rom asegs)).
Proof.
  intros f file r Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s2' m m2 lo r0 t0 t1 t2 x0 x1 a1 a2 a3 a4
         a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 F fc j0 j1 j2 Henv0 Henv2 Htp Hlive Hcl Hcf Hbd Hfr FR HART
         Hmi Hstk HR HSZ Hec Hfc Hlo Hsp63.
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & Lpop & _).
  pose proof Hstk as (Hlo0 & _ & _).
  assert (Hs128 : bv_unsigned (wz (bv_unsigned sp + -128)) = bv_unsigned sp + -128) by (apply unsigned_lit; lia).
  unfold vp_frame in FR.
  pose proof (stk_of_rw_cells asegs _ _ _ FR) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 128) with 128 in Hsfr. replace (bv_unsigned sp + -128 + 128) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ HR) as KR. clear HR.
  pose proof (keep_intro _ Henv2) as Kenv2. clear Henv2.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hstk) as Kstk. clear Hstk.
  pose proof (keep_intro _ Hec) as Kec. clear Hec.
  unfold VP_EP.
  do 15 zstep.
  unfold keep in Ksfr, KR, Kenv2, KART, Kstk, Kec.
  apply evt_done. split.
  - unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [split; [eapply (Lpop c s2' m2 _ sp _ tp lo s m _ Kenv2 Henv0); [rewrite Hs128; lia| rewrite Hs128; exact Ksfr]
                   | split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact Hfr|]. split; [apply keeps_nil| split; [exact KR | split; [exact HSZ| exact Kec]]].
  - split; [exact KART|]. split; [exact Hmi|].
    apply (stk_merge asegs m2 lo (bv_unsigned sp + -128) (bv_unsigned sp)); [exact Kstk| exact Ksfr| lia].
Qed.

(** The model, the monad laws, the nodes and the credit terms. *)
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable gfuel : nat.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variable wr_ok : St -> Z -> Prop.
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Variables (C KC : Z) (phi : DS -> Z) (PHI0 : Z).

(** gzvprintf's world inside its frame, at runtime state [Σc], state [st], memory [mm] and handle [g1], from the
    entry's [Σ], [s], [m] and handle [g0] (GzAW/PGzputcOkA's GPI): the env at sp - 128, the client framed since the
    entry, the handle at the entry's state block, the runtime, the frame cells (the entry's ra and s0..s11), the
    runtime's frames / sp0 / vsh as at the entry, the live chunks kept, the handle's API invariant and its relation
    to the entry's with the slack [U],
    the fd open for writing, [sz_keep] and errno's cell.  [VPG P] has [P] in the API invariant's place: between
    [avail_in += len] and gz_vacate's return the pending input may reach into the second half of [in], so only
    [vp_wpart] holds there. *)
Definition vp_wpart (g : G) : Prop :=
  fresh_ok g /\ msg_ok g /\ out_ok g /\ src_ok g /\ src_in g /\ size_want g
  /\ (s_ain (g_strm g) <> 0 -> in_off g = 0).

Definition VPG (P : Prop) (U : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm : mem) (lo : Z) (sp tp : word) (g0 g1 : G)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : Prop :=
  env_A addr env cl_live cl_frames RT Σc c st mm (owned (Some g1)) (wz (bv_unsigned sp + -128)) tp lo
  /\ frame c s st m mm sp ERRNO_IV
  /\ gzf st mm (addr (g_self g0)) (Some g1)
  /\ ART RT Σc mm /\ mem_inv asegs mm /\ stk asegs mm lo (bv_unsigned sp + -128)
  /\ (exists j0 j1 j2, rw_cells asegs mm (bv_unsigned sp + -128)
                         (vp_frame j0 j1 j2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra))
  /\ rt_frames RT Σc = rt_frames RT Σ /\ rt_sp0 RT Σc = rt_sp0 RT Σ /\ rt_vsh RT Σc = rt_vsh RT Σ
  /\ live_keep addr (rt_live RT Σ) (rt_live RT Σc) (owned (Some g0)) (owned (Some g1))
  /\ P /\ g_mode g1 = g_mode g0 /\ g_mode g0 = GZ_WRITE /\ g_fd g1 = g_fd g0
  /\ gz_used g1 <= gz_used g0 + U /\ x_pos (g_x g0) <= x_pos (g_x g1)
  /\ wr_ok st (g_fd g1) /\ sz_keep (Some g0) (Some g1) /\ errno_cellA mm.

Definition VPI (U : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm : mem) (lo : Z) (sp tp : word) (g0 g1 : G)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : Prop :=
  VPG (api_ok (Some g1)) U Σ Σc c s st m mm lo sp tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.

(** The contract's post, at gzvprintf's credit [CP] with the refund. *)
Definition vp_Q (CP : Z) (Σ : rts RT) (c : Cl) (s : St) (m : mem) (lo : Z) (f0 : option G) (file : Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : option G * Z -> St -> config -> Prop :=
  fun r s'' cf' => exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
      (vp_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f0 file r s'') cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - CP + cr_backo C KC phi (fst r) <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGzvprintf)%nat
    /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned f0) (owned (fst r)).

(** The finish: from the epilogue with the result [v] in a0 and the handle [g1], the contract's post. *)
Lemma vp_finish : forall (CP U v : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm : mem) (lo : Z) (g0 g1 : G)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (r0 t0 t1 t2 x0 x1 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  mat_stable PMc ->
  env c s m (owned (Some g0)) sp tp lo ->
  VPI U Σ Σc c s st m mm lo sp tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
  0 <= U <= GzPrintf.SN_TEXT_MAX -> - 2 ^ 63 <= v < 2 ^ 63 ->
  rt_credit RT Σ - CP + cr_backo C KC phi (Some g1) <= rt_credit RT Σc ->
  (length (rt_live RT Σc) <= length (rt_live RT Σ) + lv_of FGzvprintf)%nat ->
  frm0 fc -> lo + 128 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  ASTA RT Σc (pin PMc mo0)
    (eq (MS (mkR r0 (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 x0 x1 (wz v) a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6
                 x7 x8 x9 x10 x11 t3 t4 t5 t6)
            F (wz VP_EP) fc None mm (seg_rom asegs))) cf ->
  implMA asegs node nstep obsF (mret (Some g1, v)) st
    (vp_Q CP Σ c s m lo (Some g0) (addr (g_self g0)) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf.
Proof.
  intros CP U v Σ Σc c s st m mm lo g0 g1 PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         r0 t0 t1 t2 x0 x1 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 F fc
         Hms Henv0 HW HU Hv CR LV Hfc Hlo Hsp63 HA.
  destruct HW as ((Henv1 & Htp & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hgzf1 & ART1 & MI1 & STK1 & (j0 & j1 & j2 & FR1)
                  & FRS1 & SP1 & VS1 & LK1 & Hapi1 & Emd1 & Hmw0 & Efd1 & Hu1 & Hx1 & Hwr1 & Hszk1 & Hec1).
  apply (implMA_ret_evt RT AF nstep _ _ _ Σc PMc mo0 _
           (vp_post Σc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g0) (addr (g_self g0))
              (Some g1, v) st) cf Hms HA).
  - intros ms <-.
    apply (vp_exit (Some g0) (addr (g_self g0)) (Some g1, v) Σc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st
             m mm lo r0 t0 t1 t2 x0 x1 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 F fc j0 j1 j2
             Henv0 Henv1 Htp Hlive1 Hcl1 Hcf1 Hbd1 Hfr1 FR1 ART1 MI1 STK1); [| exact Hszk1| exact Hec1| exact Hfc| exact Hlo
                                                                           | exact Hsp63].
    cbn [fst snd]. split; [split; [rewrite gzw_wz; reflexivity| exact Hgzf1]|].
    split; [exact Hv|]. split; [| exact Hapi1].
    split; [intros E; discriminate E|]. intros ga gb E1 E2. injection E1 as <-. injection E2 as <-.
    split; [exact Emd1|]. split; [exact Efd1|]. split; lia.
  - intros c' Hun. destruct (asta_unpin RT Σc PMc mo0 _ c' Hun) as [HA' _].
    exists Σc. split; [exact (asta_true RT Σc PMc _ c' HA')|]. split; [exact FRS1|].
    split; [cbn [fst]; exact CR|]. split; [exact SP1|]. split; [exact VS1|]. split; [exact LV| exact LK1].
Qed.

(** The owned blocks are 8-aligned (ASan's allocator gives 16; PGzgetcOkA's [Halign]). *)
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).

(** The head's pad bytes of a handle at [A]: 16 and 4 of them, [again] at pad0's 8..12 (PGzflushA's lines). *)
Lemma vp_pads : forall (g : G) (m : mem) (A nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte),
  rw_cells asegs m A (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) ->
  length (pad0_14 g pad0) = 16%nat /\ length pad1 = 4%nat
  /\ firstn 4 (skipn 8 (pad0_14 g pad0)) = le4 (wz (g_again g)).
Proof.
  intros g m A nxt inp outp start skip how eof past rst pad0 pad1 Hhead.
  assert (Hpl : length (firstn 4 (skipn 12 (pad0_14 g pad0))) = 4%nat /\ length pad1 = 4%nat).
  { pose proof Hhead as Hh'. unfold head_cells, gz_head in Hh'. destruct Hh' as [[Hwf _] _].
    cbn [cells_wf cell_wf] in Hwf. clear - Hwf. tauto. }
  destruct Hpl as [Hpl LP1].
  split; [| split; [exact LP1| exact (vp_pad0_again g pad0 Hpl)]].
  pose proof (vp_pad0_len_le g pad0) as Hle. pose proof Hpl as Hpl'. rewrite length_firstn, length_skipn in Hpl'. lia.
Qed.

(** From gz_vacate's return (the flag false, a0 = 0; the text of [len] bytes added): the last error test, the
    epilogue, the contract's post. *)
Lemma vp_fin : forall (CP len : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm : mem) (lo : Z) (g0 g5 : G)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x2 x4 x5 x6 x7 x10 x11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  mat_stable PMc ->
  env c s m (owned (Some g0)) sp tp lo ->
  VPI len Σ Σc c s st m mm lo sp tp g0 g5 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
  0 < len <= GzPrintf.SN_TEXT_MAX ->
  rt_credit RT Σ - CP + cr_backo C KC phi (Some g5) <= rt_credit RT Σc ->
  (length (rt_live RT Σc) <= length (rt_live RT Σ) + lv_of FGzvprintf)%nat ->
  frm0 fc -> lo + 128 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  ASTA RT Σc (pin PMc mo0)
    (eq (MS (mkR (wz VP_RVA) (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 (wz (addr (g_self g0) + 120))
                 (wz (addr (g_self g0))) (wz 0) a1 a2 a3 a4 a5 a6 a7 x2 (wz len) x4 x5 x6 x7
                 (wz ((addr (g_self g0) + 120) ≫ 3 + SHB)) (wz SHB) x10 x11 t3 t4 t5 t6)
            F (wz VP_RVA) fc None mm (seg_rom asegs))) cf ->
  implMA asegs node nstep obsF
    (if negb (g_err g5 =? Z_OK) && (g_again g5 =? 0) then gret gops (Some g5, g_err g5) else gret gops (Some g5, len))
    st
    (vp_Q CP Σ c s m lo (Some g0) (addr (g_self g0)) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf.
Proof.
  intros CP len Σ Σc c s st m mm lo g0 g5 PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x2 x4 x5 x6 x7 x10 x11 t3 t4 t5 t6 F fc
         Hms Henv0 HW Hlen CR LV Hfc Hlo Hsp63 HA.
  pose proof HW as ((Henv1 & Htp & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hgzf1 & ART1 & MI1 & STK1 & _
                    & FRS1 & SP1 & VS1 & LK1 & Hapi1 & Emd1 & Hmw0 & Efd1 & Hu1 & Hx1 & Hwr1 & Hszk1 & Hec1).
  pose proof Hgzf1 as Hgc. destruct Hgc as [[Hfile Hrel] Hok]. cbn in Hfile.
  destruct (Hok g5 eq_refl) as [Hgok [Hnz Hhi]].
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  assert (INA : In (addr (g_self g0), 248) (rt_live RT Σc)).
  { rewrite Forall_forall in Hlive1. pose proof (Hlive1 _ (or_introl eq_refl)) as X. cbn [fst snd] in X.
    rewrite <- Hfile in X. exact X. }
  pose proof (af_live_range RT AF Σc mm _ _ ART1 INA) as (HAp0 & HAe & _).
  pose proof (af_sp0_range RT AF Σc mm ART1) as SP0R.
  pose proof (Halign _ _ _ _ _ _ _ Henv1) as HAL. inversion HAL as [|iv0 l0 HA8 _]. cbn [fst] in HA8.
  rewrite <- Hfile in HA8.
  assert (HAh : addr (g_self g0) + 248 < 2 ^ 47) by (clear - HAe SP0R; unfold USTACK_TOP, STACK_WIN in *; lia).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & _).
  destruct (vp_pads g5 mm _ nxt inp outp start skip how eof past rst pad0 pad1 Hhead) as (LP0 & LP1 & HAG).
  destruct (negb (g_err g5 =? Z_OK) && (g_again g5 =? 0)) eqn:Eb.
  - (* an error and no EAGAIN pending: the handle's err *)
    apply andb_true_iff in Eb as [E1 E2]. apply negb_true_iff, Z.eqb_neq in E1. apply Z.eqb_eq in E2.
    rewrite E2 in HAG. rewrite gret_mret.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf Hms HA).
    { intros ms <-. eapply (vp_w12x RT AF (addr (g_self g0)));
        first [exact HAp0 | exact HA8 | exact HAh | exact ART1 | exact INA | exact Hhead | exact LP0 | exact LP1
              | exact HAG | exact MI1 | exact E1 | (clear - Herr; unfold in_int in Herr; lia)]. }
    intros c2 HA2x. destruct (ASTA_unpack RT Σc _ _ c2 HA2x) as (ms2 & (a1x & a2x & ->) & HA2). clear HA2x.
    eapply (vp_finish CP len (g_err g5) Σ Σc c s st m mm lo g0 g5 PMc mo0 c2); try eassumption.
    + unfold GzPrintf.SN_TEXT_MAX in *. lia.
    + clear - Herr. unfold in_int in Herr. lia.
  - (* no error, or an error with EAGAIN pending: len *)
    assert (HN : g_err g5 = 0 \/ g_again g5 <> 0).
    { apply andb_false_iff in Eb as [E|E].
      - left. apply negb_false_iff, Z.eqb_eq in E. exact E.
      - right. apply Z.eqb_neq in E. exact E. }
    rewrite gret_mret.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf Hms HA).
    { intros ms <-. eapply (vp_w12l RT AF (addr (g_self g0)));
        first [exact HAp0 | exact HA8 | exact HAh | exact ART1 | exact INA | exact Hhead | exact LP0 | exact LP1
              | exact HAG | exact MI1 | exact HN | (clear - Herr; unfold in_int in Herr; lia)
              | (clear - Hagain; unfold in_int in Hagain; lia)]. }
    intros c2 HA2x. destruct (ASTA_unpack RT Σc _ _ c2 HA2x) as (ms2 & (a1x & a2x & ->) & HA2). clear HA2x.
    eapply (vp_finish CP len len Σ Σc c s st m mm lo g0 g5 PMc mo0 c2); try eassumption.
    + unfold GzPrintf.SN_TEXT_MAX in *. lia.
    + unfold GzPrintf.SN_TEXT_MAX in *. lia.
Qed.

(** gz_vacate (not a [gz_fn]: its stack budget [vac_stk] explicit) by its contract (GzAW/PGzprintfTailA). *)
Variable stack_of : gz_fn -> Z.
Variable vac_stk : Z.
Hypothesis Hstk_rt : 128 + RT_STACK <= stack_of FGzvprintf.
Hypothesis Hstk_vac : 128 + vac_stk <= stack_of FGzvprintf.
Hypothesis Hfkc : (fk_of FGz_comp <= fk_of FGzvprintf)%nat.
Hypothesis HVAC : gz_vacate_stmtA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live cl_frames RT
                    gops gfuel vac_stk wr_ok nstep fk_of C KC phi.

(** The model's last lines: the second vacate, the stalled-write arm, the last error test. *)
Definition vp_tail14 (g4 : G) (len : Z) : M St (option G * Z) :=
  gbind gops (gz_vacate gops gfuel g4)
    (fun x => let '(g5, vr5) := x in
       if (vr5 : bool) then
         let g6 := set_pos (x_pos (g_x g5) - len) (set_ain (s_ain (g_strm g5) - len) g5) in
         gbind gops (if negb (g_again g6 =? 0) then gz_error gops g6 Z_BUF_ERROR (Some msg_stalled_printf)
                     else gret gops g6)
           (fun g7 => gret gops (Some g7, g_err g7))
       else if negb (g_err g5 =? Z_OK) && (g_again g5 =? 0) then gret gops (Some g5, g_err g5)
       else gret gops (Some g5, len)).

(** From gz_vacate's entry (the text of [len] bytes added to the handle [g4]): gz_vacate by its contract (the flag
    comes back false), then [vp_fin]. *)
Lemma vp_vac : forall (CP len : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm : mem) (lo : Z) (g0 g4 : G)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x2 x4 x5 x6 x7 x10 x11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  fdfs_only PMc -> mat_stable PMc ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g0)) sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo <= bv_unsigned sp - stack_of FGzvprintf -> bv_unsigned sp mod 16 = 0 ->
  bv_unsigned sp <= rt_ceil RT Σ -> (length (rt_frames RT Σ) + fk_of FGzvprintf <= FRAMES_MAX)%nat ->
  CP <= rt_credit RT Σ ->
  VPG (vp_wpart g4) len Σ Σc c s st m mm lo sp tp g0 g4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
  0 < len <= GzPrintf.SN_TEXT_MAX ->
  g_size g4 <> 0 -> s_ain (g_strm g4) <> 0 -> s_ain (g_strm g4) < 2 ^ 31 -> gz_skp g4 = 0 ->
  rt_credit RT Σ - CP + cr_compN C KC phi g4 <= rt_credit RT Σc ->
  Z.of_nat (length (rt_live RT Σc)) <= LIVE_MAX ->
  (length (rt_live RT Σc) <= length (rt_live RT Σ) + lv_of FGzvprintf)%nat ->
  frm0 fc ->
  ASTA RT Σc (pin PMc mo0)
    (eq (MS (mkR (wz VP_RVA) (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 (wz (addr (g_self g0) + 120))
                 (wz (addr (g_self g0))) (wz (addr (g_self g0))) a1 a2 a3 a4 a5 a6 a7 x2 (wz len) x4 x5 x6 x7
                 (wz ((addr (g_self g0) + 120) ≫ 3 + SHB)) (wz SHB) x10 x11 t3 t4 t5 t6)
            F (wz VP_VAC) fc None mm (seg_rom asegs))) cf ->
  implMA asegs node nstep obsF (vp_tail14 g4 len) st
    (vp_Q CP Σ c s m lo (Some g0) (addr (g_self g0)) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf.
Proof.
  intros CP len Σ Σc c s st m mm lo g0 g4 PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x2 x4 x5 x6 x7 x10 x11 t3 t4 t5 t6 F fc
         Hfd Hms Henv HART Hcall Hlo Hsp Hceil Hfk Hcr HW Hlen Hsz Hain0 Hain31 Hskp CR LVM LV Hfc HA.
  pose proof HW as ((Henv1 & Htp & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hgzf1 & ART1 & MI1 & STK1 & (j0 & j1 & j2 & FR1)
                    & FRS1 & SP1 & VS1 & LK1 & Hapi1 & Emd1 & Hmw0 & Efd1 & Hu1 & Hx1 & Hwr1 & Hszk1 & Hec1).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Henv as (Henv0 & _).
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  assert (HTPl : TP_A < lo) by (unfold TP_A, SEGTOP_A, STACK_WIN in *; lia).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -128)) = bv_unsigned sp + -128) by (apply unsigned_lit; lia).
  assert (E16 : (bv_unsigned sp + -128) mod 16 = 0).
  { replace (bv_unsigned sp + -128) with (bv_unsigned sp + (-8) * 16) by lia. rewrite Z.mod_add by lia. exact Hsp. }
  assert (Hmw4 : g_mode g4 = GZ_WRITE) by (rewrite Emd1; exact Hmw0).
  destruct Hapi1 as (Hfresh4 & Hmsg4 & Hout4 & Hsrc4 & Hsin4 & Hszw4 & Hflat4).
  pose proof (HVAC g4 (addr (g_self g0)) Hmw4 Hsz Hain0 Hain31 Hfresh4 Hmsg4 Hout4 Hsrc4) as HV.
  unfold vp_tail14.
  rewrite gbind_mbind.
  eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
  - exact HV.
  - exact (conj Henv1 (conj Htp (conj Hlive1 (conj Hcl1 (conj Hcf1 Hbd1))))).
  - split; [split; [exact Hgzf1| reflexivity]|]. split; [exact Hwr1| exact Hec1].
  - constructor.
  - rewrite Esp. lia.
  - rewrite Esp. exact E16.
  - exact Hfc.
  - exact (pin_fdfs_only PMc mo0 Hfd).
  - exact (pin_mat_stable PMc mo0 Hms).
  - exact ART1.
  - split; [rewrite Esp; exact STK1|]. split; [rewrite SP1; exact Hsp0|].
    split; [rewrite Esp; unfold RT_STACK; lia|]. split; [rewrite Esp; lia|]. rewrite Esp. exact E16.
  - rewrite Esp, (rt_ceil_vsh RT Σ Σc VS1). lia.
  - rewrite FRS1. lia.
  - clear - CR Hcr. lia.
  - change (Z.of_nat 0) with 0. clear - LVM. lia.
  - exact HA.
  - intros [g5 vr5] st5 cf5 (Σ5 & HAs5 & FRS5 & CR5 & SP5 & VS5 & LV5 & LK5). cbv beta iota.
    cbv beta in CR5. cbn [fst] in CR5.
    destruct (asta_eq RT Σ5 _ _ cf5 HAs5) as (ms5 & (Hpost & Haft) & HC5).
    destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF5 & fc5 & m5 &
                       -> & Hfc5 & (Henv5 & _ & Hlive5 & Hcl5 & Hcf5 & Hbd5) & Hfr5 & Hkp5 & HR5).
    destruct Haft as (ART5 & MI5 & STK5). rewrite Esp in STK5. cbn [ms_mem] in ART5, MI5, STK5.
    destruct HR5 as (Ea0 & Evr & Hgzf5 & Hfresh5 & Hmsg5 & Hout5 & Hwb5 & Hused5 & Esz5 & Hxp5 & Hdir5 & Hcase5 & Hec5).
    cbn [fst snd] in *. subst vr5 e0.
    replace (ret_pc (wz VP_RVA)) with (wz VP_RVA) in HC5 by (symmetry; apply ret_pc_even; unfold VP_RVA; lia).
    destruct Hwb5 as (Emd5 & Efd5 & Hsr5 & Hsi5 & Hsw5).
    assert (Hsr5' : src_ok g5 /\ room_ok g5).
    { destruct Hcase5 as [[Eg Hle]|[Ea Es]].
      - rewrite Eg. split; [exact Hsrc4| intros _ _; exact Hle].
      - split; [intros _; exists 0; exact Es| intros _ Hn; exfalso; exact (Hn Ea)]. }
    destruct Hsr5' as [Hsrc5 Hroom5].
    assert (Hmw5 : g_mode g5 = GZ_WRITE) by (rewrite Emd5; exact Hmw4).
    assert (Hapi5 : api_ok (Some g5)).
    { apply api_of_wA; [exact Hmw5| exact Hfresh5| exact Hmsg5| exact Hout5| exact Hsrc5| exact Hroom5| | exact (Hsi5 Hsin4)
                       | exact (Hsw5 Hszw4)].
      destruct Hcase5 as [[Eg _]|[Ea _]]; [rewrite Eg; exact Hflat4| intros Hn; exfalso; exact (Hn Ea)]. }
    assert (FR5 : rw_cells asegs m5 (bv_unsigned sp + -128) (vp_frame j0 j1 j2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
    { apply (rw_cells_agree_nw asegs mm m5 _ _ FR1). intros y Hy. eapply Labove; [exact Hfr5| rewrite Esp; lia|].
      unfold ERRNO_IV. cbn [outside]. split; [|exact I]. unfold TP_A in *. lia. }
    assert (Hfr15 : frame c s st5 m m5 sp ERRNO_IV).
    { exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono _ _ _ _ _ sp _ ERRNO_IV ERRNO_IV Hfr5 ltac:(rewrite Esp; lia)
                                            (fun y Hy => Hy))). }
    assert (Hskp5 : gz_skp g5 = 0).
    { unfold gz_used in Hused5. unfold gz_skp in Hskp |- *. lia. }
    assert (HW5 : VPI len Σ Σ5 c s st5 m m5 lo sp tp g0 g5 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
    { split; [exact (conj Henv5 (conj Htp (conj Hlive5 (conj Hcl5 (conj Hcf5 Hbd5)))))|].
      split; [exact Hfr15|]. split; [exact Hgzf5|]. split; [exact ART5|]. split; [exact MI5|]. split; [exact STK5|].
      split; [exists j0, j1, j2; exact FR5|].
      split; [rewrite FRS5; exact FRS1|]. split; [rewrite SP5; exact SP1|]. split; [rewrite VS5; exact VS1|].
      split; [exact (live_keep_trans _ _ _ _ _ _ _ LK1 LK5)|].
      split; [exact Hapi5|]. split; [rewrite Emd5; exact Emd1|]. split; [exact Hmw0|].
      split; [rewrite Efd5; exact Efd1|]. split; [rewrite Hused5; exact Hu1|]. split; [rewrite Hxp5; exact Hx1|].
      split; [rewrite Efd5; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr5 Hwr1)|].
      split; [| exact Hec5].
      apply (sz_keep_trans _ _ _ Hszk1).
      apply sz_keep_of; [exact Emd5| intros _; exact Esz5| intros E; exfalso; exact (Hsz E)| lia]. }
    apply (vp_fin CP len Σ Σ5 c s st5 m m5 lo g0 g5 (fun _ => True) (cfg_model cf5) cf5 ra sp gp tp s0 s1 s2 s3 s4 s5
             s6 s7 s8 s9 s10 s11 v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 x2 x4 x5 x6 x7 x10 x11 v3 v4 v5 v6 FF5 fc5
             mat_stable_true Henv0 HW5 Hlen).
    + rewrite (cr_backo_write C KC phi g5 Hmw5). rewrite <- (cr_backN_skp0 C KC phi g5 Hskp5).
      clear - CR CR5. lia.
    + lia.
    + exact Hfc5.
    + lia.
    + exact Hsp63.
    + exact (asta_pin RT Σ5 _ _ cf5 HC5).
Qed.

(** GzWrite's [g2] (next_in pointed at [in] when nothing is pending), [nx] (where the text goes in [in]), and the
    handle after next[size - 1] = 0 (the first of gzvprintf's two NUL stores; next[0] = 0 is musl's vsnprintf's)
    (the 1.3.1 text's helpers). *)
Definition vp_g2 (g : G) : G := if s_ain (g_strm g) =? 0 then set_src (SrcIn 0) g else g.
Definition vp_nx (g : G) : Z := in_off (vp_g2 g) + s_ain (g_strm (vp_g2 g)).
Definition vp_g3 (g : G) : G :=
  set_inb (lset1 (b_data (g_in (vp_g2 g))) (vp_nx g + g_size (vp_g2 g) - 1) 0) (vp_g2 g).

(** A writing handle at the API (no caller buffer pending, its pending input from the start of [in]): [g2] is the
    handle pointed at [in], and the text goes right after the pending input. *)
Lemma vp_g2_eq : forall (g : G), src_ok g -> (s_ain (g_strm g) <> 0 -> in_off g = 0) ->
  vp_g2 g = set_src (SrcIn 0) g /\ vp_nx g = s_ain (g_strm g).
Proof.
  intros g Hs Ho. unfold vp_nx, vp_g2. destruct (Z.eqb_spec (s_ain (g_strm g)) 0) as [E|E].
  - split; [reflexivity|]. unfold in_off. cbn. lia.
  - destruct (Hs E) as [off Eo]. pose proof (Ho E) as Eoff. unfold in_off in Eoff. rewrite Eo in Eoff. cbn in Eoff.
    subst off. change (if false then set_src (SrcIn 0) g else g) with g.
    split; [| unfold in_off; rewrite Eo; lia].
    clear - Eo. destruct g. repeat match goal with st : gzstrm _ _ |- _ => destruct st end.
    cbn in Eo. subst. reflexivity.
Qed.

Lemma vp_g3_eq : forall (g : G), src_ok g -> (s_ain (g_strm g) <> 0 -> in_off g = 0) ->
  vp_g3 g = set_inb (lset1 (b_data (g_in g)) (s_ain (g_strm g) + g_size g - 1) 0) (set_src (SrcIn 0) g).
Proof. intros g Hs Ho. destruct (vp_g2_eq g Hs Ho) as [E1 E2]. unfold vp_g3. rewrite E2, E1. reflexivity. Qed.

(** [owned_set_inb_c3], [gz_ok_set_inb_c3] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzC3/PGzVprintf.v. *)
Lemma vp_owned_inb : forall (g : G) l, zlen l = zlen (b_data (g_in g)) -> owned (Some (set_inb l g)) = owned (Some g).
Proof. intros g l E. unfold GzContracts.owned, gz_allocs, gz_owned, buf_allocs, set_inb, set_in. cbn. rewrite E. reflexivity. Qed.

Lemma vp_ok_inb : forall (g : G) l, gz_ok g -> zlen l = zlen (b_data (g_in g)) -> gz_ok (set_inb l g).
Proof. intros g l H E. unfold gz_ok in *. unfold set_inb, set_in. cbn. rewrite E. exact H. Qed.

(** GzAW/PGzzeroA's [u8arr_appA], [lput_lenA] (copied: this file does not need PGzzeroA's cone). *)
Lemma vp_u8arr_app : forall (m : mem) a l1 l2,
  u8arr asegs m a (l1 ++ l2) <-> u8arr asegs m a l1 /\ u8arr asegs m (a + Z.of_nat (length l1)) l2.
Proof.
  intros m a l1 l2. unfold u8arr. rewrite bytes_at_app, length_app, Nat2Z.inj_add. split.
  - intros [[B1 B2] (Ha & Hl & W)]. split; split; try assumption.
    + split; [lia|]. split; [lia|]. intros i Hi. apply W. lia.
    + split; [lia|]. split; [lia|]. intros i Hi.
      replace (a + Z.of_nat (length l1) + i) with (a + (Z.of_nat (length l1) + i)) by lia. apply W. lia.
  - intros [[B1 (Ha & Hl & W1)] [B2 (Ha2 & Hl2 & W2)]]. split; [split; assumption|].
    split; [lia|]. split; [lia|]. intros i Hi. destruct (Z_lt_le_dec i (Z.of_nat (length l1))) as [Hlt|Hge].
    + apply W1. lia.
    + replace (a + i) with (a + Z.of_nat (length l1) + (i - Z.of_nat (length l1))) by lia. apply W2. lia.
Qed.

Lemma vp_lput_len : forall l off bs, 0 <= off -> off + zlen bs <= zlen l -> zlen (lput l off bs) = zlen l.
Proof. intros l off bs H1 H2. unfold lput, zlen in *. rewrite !length_app, length_firstn, length_skipn. lia. Qed.

(** A one-byte cell as a byte array and back ([u8arr_of_C1_c3] / [rw_C1_of_u8arr_c3] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzC3/PGzVprintf.v). *)
Lemma vp_u8arr_of_C1 : forall (m : mem) A b, rw_cells asegs m A [C1 b] -> u8arr asegs m A [b].
Proof.
  intros m A b [[W B] R]. split.
  - cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B.
  - cbn [cells_size csize Nat.add] in R. exact R.
Qed.

Lemma vp_C1_of_u8arr : forall (m : mem) A b, u8arr asegs m A [b] -> rw_cells asegs m A [C1 b].
Proof.
  intros m A b [B R]. split; [split|].
  - cbn. tauto.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B.
  - cbn [cells_size csize Nat.add]. exact R.
Qed.

Lemma vp_skipn_nth : forall (l : list Z) n, (n < length l)%nat -> skipn n l = nth n l 0 :: skipn (S n) l.
Proof. induction l as [|x l IH]; intros [|n] Hn; cbn in Hn |- *; try lia; [reflexivity|]. apply IH. lia. Qed.

(** [in] around its byte [k]: the bytes before it, the byte (as a cell, for a store), the bytes after it. *)
Lemma vp_inb_split : forall (m : mem) A (l : list Z) k, 0 <= k < zlen l ->
  u8arr asegs m A (gz_bytes l) ->
  u8arr asegs m A (gz_bytes (firstn (Z.to_nat k) l)) /\ rw_cells asegs m (A + k) [C1 (Z_to_bv 8 (lget l k))]
  /\ u8arr asegs m (A + k + 1) (gz_bytes (skipn (Z.to_nat (k + 1)) l)).
Proof.
  intros m A l k Hk H. unfold zlen in Hk.
  rewrite <- (firstn_skipn (Z.to_nat k) l) in H.
  rewrite (vp_skipn_nth l (Z.to_nat k)) in H by lia.
  unfold gz_bytes in H |- *. rewrite map_app in H. apply vp_u8arr_app in H. destruct H as [H1 H2].
  rewrite length_map, length_firstn in H2.
  replace (A + Z.of_nat (Init.Nat.min (Z.to_nat k) (length l))) with (A + k) in H2 by lia.
  change (map (Z_to_bv 8) (nth (Z.to_nat k) l 0 :: skipn (S (Z.to_nat k)) l))
    with ([Z_to_bv 8 (nth (Z.to_nat k) l 0)] ++ map (Z_to_bv 8) (skipn (S (Z.to_nat k)) l)) in H2.
  apply vp_u8arr_app in H2. destruct H2 as [H2 H3]. cbn [length] in H3. change (Z.of_nat 1) with 1 in H3.
  split; [exact H1|]. split; [exact (vp_C1_of_u8arr _ _ _ H2)|].
  replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia. exact H3.
Qed.

(** ... and back, the byte cleared: [lset1 l k 0]. *)
Lemma vp_inb_join : forall (m : mem) A (l : list Z) k, 0 <= k < zlen l ->
  u8arr asegs m A (gz_bytes (firstn (Z.to_nat k) l)) -> rw_cells asegs m (A + k) [C1 (Z_to_bv 8 0)] ->
  u8arr asegs m (A + k + 1) (gz_bytes (skipn (Z.to_nat (k + 1)) l)) ->
  u8arr asegs m A (gz_bytes (lset1 l k 0)).
Proof.
  intros m A l k Hk H1 H2 H3. unfold zlen in Hk. unfold lset1, lput. cbn [length].
  replace (Z.to_nat k + 1)%nat with (Z.to_nat (k + 1)) by lia.
  unfold gz_bytes in *. rewrite !map_app. apply (proj2 (vp_u8arr_app _ _ _ _)). split; [exact H1|].
  rewrite length_map, length_firstn.
  replace (A + Z.of_nat (Init.Nat.min (Z.to_nat k) (length l))) with (A + k) by lia.
  apply (proj2 (vp_u8arr_app _ _ _ _)). split; [exact (vp_u8arr_of_C1 _ _ _ H2)|].
  cbn [map length]. change (Z.of_nat 1) with 1. exact H3.
Qed.

(** errno's cell is the client's memory, which a call with no client writes keeps (GzEnvLaws' [law_client_keep];
    as GzAW/PGzputcOkA). *)
Hypothesis Hclkeep : law_client_keep frame client.
Hypothesis Hcl_errno : forall c s sp, client c s sp (TP_A - 164) 4.
Hypotheses (HC : 0 <= C) (HKC : 0 <= KC) (Hphi : forall d, 0 <= phi d).

Lemma vp_errno_frame : forall c s s' m m' sp, frame c s s' m m' sp [] -> errno_cellA m -> errno_cellA m'.
Proof.
  intros c s s' m m' sp Hf [v Hv]. exists v. apply (rw_cells_agree_nw asegs m m' _ _ Hv).
  intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
  exact (Hclkeep c s s' m m' sp [] (TP_A - 164) 4 x Hf (Hcl_errno c s sp) ltac:(lia) I).
Qed.

(** A point of a range that misses every interval of [W] is outside [W]. *)
Lemma vp_outside_sep : forall (W : list (Z * Z)) E n x, Forall (fun iv => E + n <= fst iv \/ snd iv <= E) W ->
  E <= x < E + n -> outside W x.
Proof.
  induction W as [|[a b] W IH]; intros E n x HF Hx; [exact I|].
  pose proof (Forall_inv HF) as H1. pose proof (Forall_inv_tail HF) as H2. cbn [fst snd] in H1.
  cbn [outside]. split; [lia| exact (IH E n x H2 Hx)].
Qed.

(** A store inside gzvprintf's frame, the free stack below it or the owned blocks keeps the env at sp - 128 and
    the client's frame since the entry (the env goes up to the entry's sp by [law_pop] and down again by
    [law_push]). *)
Lemma vp_keep : forall (c : Cl) (s st : St) (m mm mm' : mem) (lo : Z) (sp tp : word) (O0 O : list (ptr * Z)),
  env c s m O0 sp tp lo -> env c st mm O (wz (bv_unsigned sp + -128)) tp lo -> frame c s st m mm sp ERRNO_IV ->
  stk asegs mm (bv_unsigned sp + -128) (bv_unsigned sp) ->
  lo + 128 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  munch ((lo, bv_unsigned sp) :: fp_of addr O) mm mm' -> wmono asegs mm mm' -> mem_inv asegs mm' ->
  env c st mm' O (wz (bv_unsigned sp + -128)) tp lo /\ frame c s st m mm' sp ERRNO_IV.
Proof.
  intros c s st m mm mm' lo sp tp O0 O Henv0 Henv1 Hfr1 Hs Hlo Hsp63 MU WM MI.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as (Hlo0 & _ & _).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -128)) = bv_unsigned sp + -128) by (apply unsigned_lit; lia).
  pose proof (Lpop c st mm O sp (wz (bv_unsigned sp + -128)) tp lo s m O0 Henv1 Henv0 ltac:(rewrite Esp; lia)
                ltac:(rewrite Esp; exact Hs)) as HenvU.
  split.
  - exact (Lpush c st mm mm' O sp (wz (bv_unsigned sp + -128)) tp lo HenvU ltac:(rewrite Esp; lia) MU WM MI).
  - destruct (Lown c st mm mm' O sp tp lo HenvU MU WM MI) as [_ Hfr].
    exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono c st st mm mm' sp sp [] ERRNO_IV Hfr (Z.le_refl _) (fun _ _ => I))).
Qed.

(** The invariant after such a store, with the handle [g1'] it leaves at the state block (the same blocks owned). *)
Lemma vp_step : forall (P P' : Prop) (U U' : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm mm' : mem) (lo : Z)
    (sp tp : word) (g0 g1 g1' : G) (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j0 j1 j2 : list byte),
  env c s m (owned (Some g0)) sp tp lo ->
  VPG P U Σ Σc c s st m mm lo sp tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
  lo + 128 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 -> TP_A < lo ->
  munch ((lo, bv_unsigned sp) :: fp_of addr (owned (Some g1))) mm mm' -> wmono asegs mm mm' -> mem_inv asegs mm' ->
  ART RT Σc mm' ->
  rw_cells asegs mm' (bv_unsigned sp + -128) (vp_frame j0 j1 j2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  owned (Some g1') = owned (Some g1) ->
  gzf st mm' (addr (g_self g0)) (Some g1') -> P' ->
  g_mode g1' = g_mode g1 -> g_fd g1' = g_fd g1 ->
  gz_used g1' <= gz_used g0 + U' -> x_pos (g_x g0) <= x_pos (g_x g1') -> sz_keep (Some g0) (Some g1') ->
  VPG P' U' Σ Σc c s st m mm' lo sp tp g0 g1' ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.
Proof.
  intros P P' U U' Σ Σc c s st m mm mm' lo sp tp g0 g1 g1' ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j1 j2
         Henv0 HW Hlo Hsp63 HTP MU WM MI' ART' FR' EO Hgzf' Hapi' Emd' Efd' Hu' Hx' Hszk'.
  destruct HW as ((Henv1 & Htp & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hgzf1 & ART1 & MI1 & STK1 & (k0 & k1 & k2 & FR1)
                  & FRS1 & SP1 & VS1 & LK1 & Hapi1 & Emd1 & Hmw0 & Efd1 & Hu1 & Hx1 & Hwr1 & Hszk1 & Hec1).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as (Hlo0 & _ & _).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -128)) = bv_unsigned sp + -128) by (apply unsigned_lit; lia).
  unfold vp_frame in FR1.
  pose proof (stk_of_rw_cells asegs _ _ _ FR1) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 128) with 128 in Hsfr. replace (bv_unsigned sp + -128 + 128) with (bv_unsigned sp) in Hsfr by lia.
  destruct (vp_keep c s st m mm mm' lo sp tp (owned (Some g0)) (owned (Some g1)) Henv0 Henv1 Hfr1 Hsfr Hlo Hsp63 MU WM
              MI') as [Henv' Hfr'].
  pose proof (Lstk _ _ _ _ _ _ _ Henv') as STK'. rewrite Esp in STK'.
  assert (Hec' : errno_cellA mm').
  { destruct Hec1 as [v Hv]. exists v. apply (rw_cells_agree_nw asegs mm mm' _ _ Hv). intros x Hx.
    cbn [cells_size csize Nat.add Z.of_nat] in Hx. apply MU. cbn [outside]. split; [lia|].
    apply (vp_outside_sep _ (TP_A - 164) 4 (bv_unsigned x)
             (Lcsep c st mm (owned (Some g1)) (wz (bv_unsigned sp + -128)) tp lo (TP_A - 164) 4 Henv1
                (Hcl_errno c st _))). lia. }
  unfold VPG. rewrite EO.
  split; [exact (conj Henv' (conj Htp (conj Hlive1 (conj Hcl1 (conj Hcf1 Hbd1)))))|].
  split; [exact Hfr'|]. split; [exact Hgzf'|]. split; [exact ART'|]. split; [exact MI'|]. split; [exact STK'|].
  split; [exists j0, j1, j2; exact FR'|].
  split; [exact FRS1|]. split; [exact SP1|]. split; [exact VS1|]. split; [exact LK1|].
  split; [exact Hapi'|]. split; [rewrite Emd'; exact Emd1|]. split; [exact Hmw0|].
  split; [rewrite Efd'; exact Efd1|]. split; [exact Hu'|]. split; [exact Hx'|].
  split; [rewrite Efd'; exact Hwr1|]. split; [exact Hszk'| exact Hec'].
Qed.

(** The shadow byte of an address in a live chunk: 0, or a partial granule covering it. *)
Lemma vp_shadow : forall (Σ : rts RT) (m : mem) (Bi N Ab : Z), ART RT Σ m -> In (Bi, N) (rt_live RT Σ) ->
  Bi <= Ab < Bi + N -> 0 <= Ab -> exists b : byte, bytes_at asegs m (Ab ≫ 3 + SHB) [b] /\ sh_ok b Ab.
Proof.
  intros Σ m Bi N Ab HA IN Hr H0.
  destruct (proj2 (af_acc_live RT AF Σ m Bi N HA IN) (Ab - Bi) ltac:(lia)) as (b & HB & SB).
  replace (Bi + (Ab - Bi)) with Ab in HB, SB by lia.
  exists b. split; [| exact SB]. unfold shad in HB.
  replace (Ab ≫ 3) with (Ab / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity). exact HB.
Qed.

(** GzAW/PGzwriteA's [zw_ok_cp]. *)
Lemma vp_ok_cp : forall (g : G) l a p, gz_ok g -> zlen l = zlen (b_data (g_in g)) -> 0 <= a < 2 ^ 32 ->
  - POS_MAX <= p <= POS_MAX -> gz_ok (set_pos p (set_ain a (set_inb l g))).
Proof. intros g l a p H Hl Ha Hp. unfold gz_ok in *. destruct g; cbn in *. unfold in_int in *. rewrite Hl. intuition lia. Qed.

(** [in] with next[size - 1] = 0 stored, as the part before the window [ain, ain + sz), the window (its last byte
    the NUL), and the part after. *)
Lemma vp_in_before : forall (m : mem) (inp : Z) (data : list Z) ain sz,
  0 <= ain -> 1 <= sz -> ain + sz <= zlen data ->
  u8arr asegs m inp (gz_bytes (lset1 data (ain + sz - 1) 0)) ->
  u8arr asegs m inp (gz_bytes (firstn (Z.to_nat ain) data))
  /\ u8arr asegs m (inp + ain) (gz_bytes (lsub data ain (sz - 1) ++ [0]))
  /\ u8arr asegs m (inp + ain + sz) (gz_bytes (skipn (Z.to_nat (ain + sz)) data)).
Proof.
  intros m inp data ain sz H1 H2 H3 Hin.
  assert (Z3 : zlen (lset1 data (ain + sz - 1) 0) = zlen data) by (apply zlen_lset1_c3; lia).
  rewrite (split3_c3 (lset1 data (ain + sz - 1) 0) ain sz) in Hin by lia.
  rewrite !gz_bytes_app_c3 in Hin. apply u8arr_app_c3 in Hin. destruct Hin as [HinA Hin].
  apply u8arr_app_c3 in Hin. destruct Hin as [HW HinC].
  rewrite firstn_lset1_far_c3 in HinA by (unfold zlen in *; lia).
  rewrite gz_bytes_length_c3, length_firstn in HW.
  replace (inp + Z.of_nat (Init.Nat.min (Z.to_nat ain) (length (lset1 data (ain + sz - 1) 0)))) with (inp + ain) in HW
    by (unfold zlen in *; lia).
  rewrite (lsub_lset1_last_c3 data ain sz 0) in HW by lia.
  rewrite gz_bytes_length_c3, length_firstn, gz_bytes_length_c3 in HinC.
  rewrite skipn_lset1_far_c3 in HinC by (unfold zlen in *; lia).
  assert (L2 : Z.of_nat (length (lsub (lset1 data (ain + sz - 1) 0) ain sz)) = sz).
  { pose proof (zlen_lsub_c3 (lset1 data (ain + sz - 1) 0) ain sz ltac:(lia) ltac:(lia) ltac:(lia)) as E.
    unfold zlen in E. exact E. }
  replace (inp + Z.of_nat (Init.Nat.min (Z.to_nat ain) (length (lset1 data (ain + sz - 1) 0))) +
           Z.of_nat (length (lsub (lset1 data (ain + sz - 1) 0) ain sz)))
    with (inp + ain + sz) in HinC by (rewrite L2; unfold zlen in *; lia).
  split; [exact HinA|]. split; [exact HW| exact HinC].
Qed.

(** ... and [in] after vsnprintf wrote the window: the model's bytes. *)
Lemma vp_in_after : forall (m : mem) (inp : Z) (data X : list Z) ain sz,
  0 <= ain -> 1 <= sz -> ain + sz <= zlen data -> 1 <= zlen X <= sz ->
  u8arr asegs m inp (gz_bytes (firstn (Z.to_nat ain) data)) ->
  u8arr asegs m (inp + ain) (gz_bytes (lput (lsub data ain (sz - 1) ++ [0]) 0 X)) ->
  u8arr asegs m (inp + ain + sz) (gz_bytes (skipn (Z.to_nat (ain + sz)) data)) ->
  u8arr asegs m inp (gz_bytes (lput (lset1 (lset1 data (ain + sz - 1) 0) ain 0) ain X)).
Proof.
  intros m inp data X ain sz H1 H2 H3 H4 HinA HW HinC.
  rewrite (inb2_split_c3 data X ain sz) by lia.
  assert (LW : zlen (lsub data ain (sz - 1) ++ [0]) = sz).
  { rewrite zlen_app_c3, zlen_lsub_c3 by lia. change (zlen [0]) with 1. lia. }
  rewrite (gz_bytes_app_c3 (firstn (Z.to_nat ain) data)), (gz_bytes_app_c3 (lput (lsub data ain (sz - 1) ++ [0]) 0 X)).
  apply (proj2 (u8arr_app_c3 asegs _ _ _ _)). split; [exact HinA|].
  rewrite gz_bytes_length_c3, length_firstn.
  replace (inp + Z.of_nat (Init.Nat.min (Z.to_nat ain) (length data))) with (inp + ain) by (unfold zlen in *; lia).
  apply (proj2 (u8arr_app_c3 asegs _ _ _ _)). split; [exact HW|].
  rewrite gz_bytes_length_c3.
  replace (inp + ain + Z.of_nat (length (lput (lsub data ain (sz - 1) ++ [0]) 0 X))) with (inp + ain + sz);
    [exact HinC|].
  pose proof (zlen_lput_c3 (lsub data ain (sz - 1) ++ [0]) X 0 ltac:(lia) ltac:(lia)) as E. unfold zlen in E, LW. lia.
Qed.

(** vsnprintf's caller buffers at its call (memory [m1], runtime [Σc]), from gzvprintf's entry's: the window (given),
    the format (a literal row's when static, else on the stack above the va area), the "%s" strings (at or above
    sp, by [vargs]) (the 1.3.1 text's). *)
Lemma vp_bs : forall (Σ0 Σc : rts RT) (m m1 : mem) (sp : word) (Fm VA D n : Z) (fmt : list Z) (slots : list word)
    (args : list gz_arg),
  ART RT Σ0 m -> ART RT Σc m1 -> rt_sp0 RT Σc = rt_sp0 RT Σ0 -> rt_vsh RT Σc = rt_vsh RT Σ0 ->
  rt_sp0 RT Σ0 - STACK_WIN <= bv_unsigned sp ->
  IcptSnA.fmt_inA asegs m Fm VA fmt -> GzPrintf.vargs asegs m (bv_unsigned sp) VA slots args ->
  (IcptSnA.fmt_atA asegs Fm fmt -> exists L k, In (L, k) ACC_LITS /\ L <= Fm /\ Fm + zlen fmt + 1 <= L + k) ->
  Forall (fun '(B, n) => 0 < n -> acc asegs m B n /\ rng_class RT Σ0 B n)
    ((Fm, zlen fmt + 1) :: IcptSnA.str_bufs slots args) ->
  (0 < n -> acc asegs m1 D n /\ rng_class RT Σc D n) ->
  Forall (fun '(B, n) => 0 < n -> acc asegs m1 B n /\ rng_class RT Σc B n)
    ((D, n) :: (Fm, zlen fmt + 1) :: IcptSnA.str_bufs slots args).
Proof.
  intros Σ0 Σc m m1 sp Fm VA D n fmt slots args HART0 HART1 Esp0 Evsh Hsp Hfmt Hva Hlit HBs HD.
  constructor; [exact HD|].
  pose proof Hva as (_ & HVA & Hok).
  assert (Hstr : Forall (fun '(B, _) => bv_unsigned sp <= B) (IcptSnA.str_bufs slots args)).
  { clear - Hok. revert slots Hok. induction args as [|a args IH]; intros slots Hok.
    - destruct slots; constructor.
    - destruct slots as [|w slots]; [cbn in Hok; contradiction|].
      cbn in Hok. destruct Hok as [Ha Hrest].
      destruct a as [v|b|str]; cbn [IcptSnA.str_bufs]; [exact (IH slots Hrest)| exact (IH slots Hrest)|].
      constructor; [| exact (IH slots Hrest)].
      cbn in Ha. destruct Ha as (slack & _ & _ & _ & Hle). exact Hle. }
  destruct Hfmt as [Hat | (Hb & Hc & Hlo & Hvf & Hhi & Hp)].
  - (* a static format, inside a literal row *)
    destruct (Hlit Hat) as (L & k & HinL & HL1 & HL2).
    pose proof Hat as (_ & _ & HF1 & HF2 & _).
    constructor.
    + intros Hn. split.
      * pose proof (af_acc_lits RT AF Σc m1 HART1) as HL. rewrite Forall_forall in HL.
        specialize (HL _ HinL). cbn [fst snd] in HL.
        intros i Hi. destruct (HL (Fm - L + i) ltac:(lia)) as (b & Hb & Hok').
        exists b. replace (L + (Fm - L + i)) with (Fm + i) in Hb, Hok' by lia. split; assumption.
      * right; right; right. unfold GzPrintf.FMT_LO, GzPrintf.FMT_HI in *. unfold SEGTOP_A. lia.
    + exact (bs_stack_after RT AF Σ0 Σc m m1 (bv_unsigned sp) _ HART0 HART1 Esp0 Evsh Hsp Hstr
               (Forall_inv_tail HBs)).
  - (* a format on the stack, at or above the va area *)
    apply (bs_stack_after RT AF Σ0 Σc m m1 (bv_unsigned sp) _ HART0 HART1 Esp0 Evsh Hsp);
      [constructor; [cbn; lia| exact Hstr]| exact HBs].
Qed.

(** The format and the va_list, at or above sp, in memory unchanged there ([vargs_agree_c3] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzC3/PGzVprintf.v). *)
Lemma vp_vargs_keep : forall (m m' : mem) sp sp' VA slots args,
  GzPrintf.vargs asegs m sp VA slots args -> (forall x : word, sp <= bv_unsigned x -> m' x = m x) -> sp' <= sp ->
  GzPrintf.vargs asegs m' sp' VA slots args.
Proof.
  intros m m' sp sp' VA slots args (BY & HVA & HA) Hab Hsp. split; [|split; [lia|]].
  - eapply bytes_at_agree; [exact BY|]. intros x Hx. apply Hab. lia.
  - clear BY. revert slots HA. induction args as [|a args IH]; intros slots HA; [exact I|].
    destruct slots as [|w slots]; [destruct HA|]. destruct HA as [H1 H2]. split; [|apply IH; exact H2].
    destruct a as [v|b|str]; cbn in H1 |- *; try exact H1.
    destruct H1 as (slack & BS & HF & PAD & HSP). exists slack. split; [|split; [exact HF|split; [exact PAD|lia]]].
    eapply bytes_at_agree; [exact BS|]. intros x Hx. apply Hab. lia.
Qed.

Lemma vp_fmt_keep : forall (m m' : mem) Fm VA fmt sp, IcptSnA.fmt_inA asegs m Fm VA fmt -> sp <= VA ->
  (forall x : word, sp <= bv_unsigned x -> m' x = m x) -> IcptSnA.fmt_inA asegs m' Fm VA fmt.
Proof.
  intros m m' Fm VA fmt sp [H | (B & HF & H1 & H2 & H3 & H4)] Hsp Hab; [left; exact H| right].
  split; [| exact (conj HF (conj H1 (conj H2 (conj H3 H4))))].
  eapply bytes_at_agree; [exact B|]. intros x Hx. apply Hab. lia.
Qed.

(** The model from the formatting on (GzWrite.gzvprintf's lines after the first vacate's error tests). *)
Definition vp_body (gv : G) (fmt : list Z) (args : list gz_arg) : M St (option G * Z) :=
  let g2 := if s_ain (g_strm gv) =? 0 then set_src (SrcIn 0) gv else gv in
  let nx := in_off g2 + s_ain (g_strm g2) in
  let sz := g_size g2 in
  let inb1 := lset1 (lset1 (b_data (g_in g2)) (nx + sz - 1) 0) nx 0 in
  let '(inb2, len) :=
    match gvsnprintf gops fmt args with
    | None => (inb1, -1)
    | Some out => (lput inb1 nx (firstn (Z.to_nat (Z.min (zlen out) (sz - 1))) out ++ [0]), zlen out)
    end in
  let g3 := set_inb inb2 g2 in
  if (len =? 0) || (len <? 0) || (len >=? sz) || negb (lget inb2 (nx + sz - 1) =? 0) then
    gret gops (Some g3, 0)
  else vp_tail14 (set_pos (x_pos (g_x g3) + len) (set_ain (s_ain (g_strm g3) + len) g3)) len.

(** ... at a writing handle of the API (its pending input from the start of [in]) and a text [out]. *)
Lemma vp_body_eq : forall (gv : G) (fmt : list Z) (args : list gz_arg) (out : list Z),
  gvsnprintf gops fmt args = Some out -> src_ok gv -> (s_ain (g_strm gv) <> 0 -> in_off gv = 0) ->
  vp_body gv fmt args
  = (if (zlen out =? 0) || (zlen out <? 0) || (zlen out >=? g_size gv)
        || negb (lget (lput (lset1 (lset1 (b_data (g_in gv)) (s_ain (g_strm gv) + g_size gv - 1) 0)
                                   (s_ain (g_strm gv)) 0) (s_ain (g_strm gv))
                            (firstn (Z.to_nat (Z.min (zlen out) (g_size gv - 1))) out ++ [0]))
                      (s_ain (g_strm gv) + g_size gv - 1) =? 0)
     then gret gops (Some (set_inb (lput (lset1 (lset1 (b_data (g_in gv)) (s_ain (g_strm gv) + g_size gv - 1) 0)
                                               (s_ain (g_strm gv)) 0) (s_ain (g_strm gv))
                                        (firstn (Z.to_nat (Z.min (zlen out) (g_size gv - 1))) out ++ [0]))
                             (set_src (SrcIn 0) gv)), 0)
     else vp_tail14 (set_pos (x_pos (g_x gv) + zlen out)
                       (set_ain (s_ain (g_strm gv) + zlen out)
                          (set_inb (lput (lset1 (lset1 (b_data (g_in gv)) (s_ain (g_strm gv) + g_size gv - 1) 0)
                                               (s_ain (g_strm gv)) 0) (s_ain (g_strm gv))
                                        (firstn (Z.to_nat (Z.min (zlen out) (g_size gv - 1))) out ++ [0]))
                             (set_src (SrcIn 0) gv)))) (zlen out)).
Proof.
  intros gv fmt args out E Hs Ho. destruct (vp_g2_eq gv Hs Ho) as [E2 _]. unfold vp_g2 in E2.
  unfold vp_body. rewrite E. cbv zeta. rewrite E2. reflexivity.
Qed.

(** vsnprintf's interceptor by its contract (IcptSnA's [vsn_callA]), its stack within gzvprintf's. *)
Variable vsn_stkA : Z.
Hypothesis Hvsn_stk : 128 + vsn_stkA <= stack_of FGzvprintf.
Hypothesis HVSN : IcptSnA.vsn_callA addr env frame cl_live cl_frames RT nstep gops vsn_stkA.

(** From [VP_F] (the first vacate done, its error tests passed; the handle [gv], buffers allocated, no seek
    pending): next_in = in when nothing is pending, next[size - 1] = 0, vsnprintf by [vsn_callA], the length tests,
    the two stores, then [vp_vac].  The handle's [gz_rel] is opened once here: the walks know next_in's value, which
    [gz_fields] does not pin while no input is pending. *)
Lemma vp_from_f : forall (CP : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm : mem) (lo : Z) (g0 gv : G)
    (fmt : list Z) (args : list gz_arg) (slots : list word) (out : list Z) (Fm VA : Z)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (rr t0 t1 t2 a0 a1 a2 a3 a4 a7 x11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  fdfs_only PMc -> mat_stable PMc ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g0)) sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo <= bv_unsigned sp - stack_of FGzvprintf -> bv_unsigned sp mod 16 = 0 ->
  bv_unsigned sp <= rt_ceil RT Σ -> (length (rt_frames RT Σ) + fk_of FGzvprintf <= FRAMES_MAX)%nat ->
  CP <= rt_credit RT Σ ->
  gz_room (Some g0) GzPrintf.SN_TEXT_MAX ->
  IcptSnA.fmt_inA asegs m Fm VA fmt -> GzPrintf.vargs asegs m (bv_unsigned sp) VA slots args ->
  IcptSnA.vsn_placeA Fm VA fmt slots args ->
  (IcptSnA.fmt_atA asegs Fm fmt -> exists L k, In (L, k) ACC_LITS /\ L <= Fm /\ Fm + zlen fmt + 1 <= L + k) ->
  Forall (fun '(B, n) => 0 < n -> acc asegs m B n /\ rng_class RT Σ B n)
    ((Fm, zlen fmt + 1) :: IcptSnA.str_bufs slots args) ->
  gvsnprintf gops fmt args = Some out -> IcptSnA.vsn_shapeA fmt args -> zlen out <= GzPrintf.SN_TEXT_MAX ->
  VPI 0 Σ Σc c s st m mm lo sp tp g0 gv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
  g_size gv <> 0 -> gz_skp gv = 0 ->
  rt_credit RT Σ - CP + (gz_PhiN C KC phi gv + (C + KC) * zlen out) <= rt_credit RT Σc ->
  Z.of_nat (length (rt_live RT Σc)) <= LIVE_MAX ->
  (length (rt_live RT Σc) <= length (rt_live RT Σ) + lv_of FGzvprintf)%nat ->
  frm0 fc ->
  ASTA RT Σc (pin PMc mo0)
    (eq (MS (mkR rr (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 (wz (addr (g_self g0) + 120)) (wz (addr (g_self g0)))
                 a0 a1 a2 a3 a4 (wz (addr (g_self g0) + 144)) (wz ((addr (g_self g0) + 136) ≫ 3 + SHB)) a7
                 (wz VA) (wz Fm) (wz 1) (wz (addr (g_self g0) + 40)) (wz (addr (g_self g0) + 136))
                 (wz (addr (g_self g0) + 48)) (wz ((addr (g_self g0) + 120) ≫ 3 + SHB)) (wz SHB)
                 (wz ((addr (g_self g0) + 40) ≫ 3 + SHB)) x11 t3 t4 t5 t6)
            F (wz VP_F) fc None mm (seg_rom asegs))) cf ->
  implMA asegs node nstep obsF (vp_body gv fmt args) st
    (vp_Q CP Σ c s m lo (Some g0) (addr (g_self g0)) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf.
Proof.
  intros CP Σ Σc c s st m mm lo g0 gv fmt args slots out Fm VA PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
         s11 rr t0 t1 t2 a0 a1 a2 a3 a4 a7 x11 t3 t4 t5 t6 F fc
         Hfdo Hms Henv HART Hcall Hlo Hsp Hceil Hfk Hcr Hroom Hfmt Hva Hpl Hlit HBs Hgv Hsh Hol HW Hsz Hskp CR LVM LV
         Hfc HA.
  pose proof HW as ((Henv1 & Htp & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hgzf1 & ART1 & MI1 & STK1 & (j0 & j1 & j2 & FR1)
                    & FRS1 & SP1 & VS1 & LK1 & Hapi1 & Emd1 & Hmw0 & Efd1 & Hu1 & Hx1 & Hwr1 & Hszk1 & Hec1).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Henv as (Henv0 & _).
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  assert (HTPl : TP_A < lo) by (unfold TP_A, SEGTOP_A, STACK_WIN in *; lia).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo128 : lo + 128 <= bv_unsigned sp) by (clear - Hlo Hstk_rt; lia).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -128)) = bv_unsigned sp + -128) by (apply unsigned_lit; lia).
  assert (E16 : (bv_unsigned sp + -128) mod 16 = 0).
  { replace (bv_unsigned sp + -128) with (bv_unsigned sp + (-8) * 16) by lia. rewrite Z.mod_add by lia. exact Hsp. }
  assert (LOWc : rt_sp0 RT Σc - STACK_WIN <= lo) by (rewrite SP1; exact Hsp0).
  assert (Hmwv : g_mode gv = GZ_WRITE) by (rewrite Emd1; exact Hmw0).
  destruct (Hapi1 gv eq_refl) as (Hsrcv & Hwav & _).
  destruct (Hwav Hmwv) as (Hfreshv & Hroomv & Hsinv & Hmsgv & Houtv & Hflatv & Hszwv).
  rewrite (vp_body_eq gv fmt args out Hgv Hsrcv Hflatv).
  pose proof Hgzf1 as Hgc. destruct Hgc as [[Hfile Hrel] Hok]. cbn in Hfile.
  destruct (Hok gv eq_refl) as [Hgok [Hnz Hhi]].
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  assert (Hout0 : 0 <= zlen out) by (unfold zlen; lia).
  assert (PhiNn : 0 <= gz_PhiN C KC phi gv).
  { pose proof (gz_phi_nonneg phi Hphi gv) as P1. pose proof (gz_ind_range gv) as P2. unfold gz_PhiN.
    clear - P1 P2 HC HKC Hain. nia. }
  assert (OLn : 0 <= (C + KC) * zlen out) by (apply Z.mul_nonneg_nonneg; [clear - HC HKC; lia| exact Hout0]).
  remember (addr (g_self g0)) as A eqn:EA.
  assert (INA : In (A, 248) (rt_live RT Σc)).
  { rewrite Forall_forall in Hlive1. pose proof (Hlive1 _ (or_introl eq_refl)) as Xl. cbn [fst snd] in Xl.
    rewrite <- Hfile in Xl. exact Xl. }
  pose proof (af_live_range RT AF Σc mm _ _ ART1 INA) as (HAp0 & HAe & HAseg).
  pose proof (af_sp0_range RT AF Σc mm ART1) as SP0Rc.
  pose proof (Halign _ _ _ _ _ _ _ Henv1) as HAL. inversion HAL as [|iv0 l0 HA8 _]. cbn [fst] in HA8.
  rewrite <- Hfile in HA8.
  assert (HAlo : A + 248 <= lo) by (clear - HAe LOWc; lia).
  assert (HAh : A + 248 < 2 ^ 47) by (clear - HAe SP0Rc; unfold USTACK_TOP, STACK_WIN in *; lia).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfld & Hmem & Hz & Hdisj & Hrng).
  unfold GZ_OFF_STRM in Hzs.
  pose proof Hfld as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9).
  destruct (Q1 Hsz) as (qin & Epin & Einp).
  assert (Hdl : zlen (b_data (g_in gv)) = 2 * g_size gv) by (rewrite (Hinlen Hsz), Hmwv; reflexivity).
  assert (Hinr : 0 < inp /\ inp + 2 * g_size gv < 2 ^ 63).
  { pose proof Hrng as R. unfold gz_fp, gz_allocs, fp_of in R. rewrite (zf_owned_split _ _ gv qin Hsz Epin) in R.
    cbn [map fst snd] in R. apply Forall_inv_tail in R. apply Forall_inv in R. cbn [fst snd] in R.
    rewrite <- Einp, Hdl in R. lia. }
  assert (Hsep_in : A + 248 <= inp \/ inp + 2 * g_size gv <= A).
  { pose proof Hdisj as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (zf_owned_split _ _ gv qin Hsz Epin) in D.
    cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
    rewrite <- Hfile, <- Einp in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl in D1. lia. }
  assert (Eow : owned (Some gv)
                = (g_self gv, GZ_STATE_SIZE) :: (qin, zlen (b_data (g_in gv))) :: zf_rest dblocks iblocks gv).
  { change (owned (Some gv)) with ((g_self gv, GZ_STATE_SIZE) :: gz_owned dblocks iblocks gv).
    rewrite (zf_owned_split _ _ gv qin Hsz Epin). reflexivity. }
  assert (INP : In (inp, zlen (b_data (g_in gv))) (rt_live RT Σc)).
  { pose proof Hlive1 as L. rewrite Eow in L. pose proof (Forall_inv (Forall_inv_tail L)) as Xl. cbn [fst snd] in Xl.
    rewrite <- Einp in Xl. exact Xl. }
  pose proof (af_live_range RT AF Σc mm _ _ ART1 INP) as (_ & HPe & HPseg).
  assert (Hin_b : In (A, A + 248) (fp_of addr (owned (Some gv)))).
  { rewrite Eow. cbn [fp_of map fst snd]. left. rewrite <- Hfile. reflexivity. }
  assert (Hin_c : In (inp, inp + zlen (b_data (g_in gv))) (fp_of addr (owned (Some gv)))).
  { rewrite Eow. cbn [fp_of map fst snd]. right; left. rewrite <- Einp. reflexivity. }
  assert (Eni : s_ain (g_strm gv) <> 0 -> ni = inp).
  { intros Ha. destruct Hsinv as [off Eoff]. pose proof (Q7 Ha) as E7. rewrite Eoff in E7.
    pose proof (Hflatv Ha) as Eio. unfold in_off in Eio. rewrite Eoff in Eio. lia. }
  assert (Hav : 0 <= s_ain (g_strm gv) <= g_size gv).
  { destruct (Z.eq_dec (s_ain (g_strm gv)) 0) as [E|E]; [clear - E Hsize; lia|].
    pose proof (Hroomv Hsz E) as R. rewrite (Hflatv E) in R. clear - R Hain. lia. }
  assert (Hsz31 : 0 < g_size gv < 2 ^ 31) by (clear - Hsize Hsz; lia).
  assert (Hsz1 : 1 <= g_size gv) by (clear - Hsz31; lia).
  assert (Hfit2 : s_ain (g_strm gv) + g_size gv <= zlen (b_data (g_in gv))) by (clear - Hav Hdl; lia).
  assert (HPh : inp + zlen (b_data (g_in gv)) < 2 ^ 47) by (clear - HPe SP0Rc; unfold USTACK_TOP, STACK_WIN in *; lia).
  assert (HPlo : inp + zlen (b_data (g_in gv)) <= lo) by (clear - HPe LOWc; lia).
  (* the walk to VP_N: next_in = in when nothing is pending *)
  apply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _
           (fun ms => exists (m1 : mem) (b1 : word),
              ms = MS (mkR rr (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 (wz (A + 120)) (wz A)
                           (wz (s_ain (g_strm gv))) b1 a2 a3 a4
                           (wz (A + 144)) (wz ((A + 136) ≫ 3 + SHB)) a7 (wz VA) (wz Fm) (wz 1) (wz (A + 40))
                           (wz (A + 136)) (wz (A + 48)) (wz ((A + 120) ≫ 3 + SHB)) (wz SHB)
                           (wz ((A + 40) ≫ 3 + SHB)) (wz ((A + 144) ≫ 3 + SHB)) t3 t4 t5 t6)
                      F (wz VP_N) fc None m1 (seg_rom asegs)
              /\ rw_cells asegs m1 A (head_cells addr gv nxt inp outp start skip how eof past rst pad0 pad1)
              /\ rw_cells asegs m1 (A + 136) (zs_head inp (s_ain (g_strm gv)) ti no ao to p1 p2)
              /\ munch [(A + 136, A + 144)] mm m1 /\ wmono asegs mm m1 /\ mem_inv asegs m1)
           cf Hms HA).
  { intros ms <-. destruct (Z.eq_dec (s_ain (g_strm gv)) 0) as [E0|E0].
    - rewrite E0 in Hzs |- *.
      eapply (evt_mono asegs);
        [ eapply (vp_w9z RT AF A) with (lo := lo);
            first [exact HAp0 | exact HA8 | exact HAh | exact ART1 | exact LOWc | exact INA | exact Hhead | exact Hzs
                  | exact MI1]
        | intros ms' (m1 & b1 & -> & G1 & Z1 & MU1 & WM1 & MI1'); exists m1, b1;
          split; [reflexivity|]; split; [exact G1|]; split; [exact Z1|]; split; [exact MU1|];
          split; [exact WM1| exact MI1'] ].
    - eapply (evt_mono asegs);
        [ eapply (vp_w9p RT AF A) with (ni := ni) (ai := s_ain (g_strm gv));
            first [exact HAp0 | exact HA8 | exact HAh | exact ART1 | exact INA | exact Hhead | exact Hzs | exact MI1
                  | (clear - Hain E0; lia)]
        | intros ms' ->; exists mm, a1; split; [reflexivity|]; split; [exact Hhead|];
          split; [rewrite <- (Eni E0); exact Hzs|]; split; [apply munch_refl|]; split; [apply wmono_refl| exact MI1] ]. }
  intros c2 HA2x.
  destruct (ASTA_unpack RT Σc _ _ c2 HA2x) as (ms2 & (m1 & b1 & -> & GH1 & ZS1 & MU1 & WM1 & MI1') & HA2).
  clear HA2x.
  assert (ARTm1 : ART RT Σc m1).
  { apply (ART_of_munch RT AF Σc mm m1 _ lo ART1 LOWc MU1 WM1).
    apply wclient_cons; [| apply wclient_nil]. intros y Hy. right; right; left. exists A, 248.
    split; [exact INA| clear - Hy; lia]. }
  (* [in] at m1, around the byte next[size - 1] *)
  pose proof Hmem as (Hinm & _). specialize (Hinm Hsz).
  assert (Hin1 : u8arr asegs m1 inp (gz_bytes (b_data (g_in gv)))).
  { eapply u8arr_transport; [exact Hinm| exact MU1| exact WM1|]. unfold gz_bytes. rewrite length_map.
    cbn [disjoint_from]. clear - Hsep_in Hdl. unfold zlen in Hdl. split; [lia| exact I]. }
  pose (Ab := inp + s_ain (g_strm gv) + (g_size gv - 1)).
  assert (EAb : Ab = inp + s_ain (g_strm gv) + (g_size gv - 1)) by reflexivity. clearbody Ab.
  assert (Hk : 0 <= s_ain (g_strm gv) + g_size gv - 1 < zlen (b_data (g_in gv))) by (clear - Hav Hsz31 Hdl; lia).
  destruct (vp_inb_split m1 inp (b_data (g_in gv)) (s_ain (g_strm gv) + g_size gv - 1) Hk Hin1) as (HinA1 & HB1 & HinC1).
  replace (inp + (s_ain (g_strm gv) + g_size gv - 1)) with Ab in HB1, HinC1 by (clear - EAb; lia).
  assert (HAbr : inp <= Ab < inp + zlen (b_data (g_in gv))) by (clear - EAb Hav Hsz31 Hdl; lia).
  destruct (vp_shadow Σc m1 inp (zlen (b_data (g_in gv))) Ab ARTm1 INP HAbr ltac:(clear - HAbr Hinr; lia))
    as (bsh & HBsh & SBsh).
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ c2 Hms HA2).
  { intros ms <-.
    eapply (vp_w9v RT AF A) with (seek := g_seek gv) (lo := lo) (Bi := inp) (N := zlen (b_data (g_in gv))) (Ab := Ab)
                                 (b := bsh);
      first [exact HAp0 | exact HA8 | exact HAh | exact ARTm1 | exact LOWc | exact INA | exact INP | exact GH1 | exact ZS1
            | exact HBsh | exact SBsh | exact HB1 | exact MI1' | exact EAb | exact HAbr | exact Hsz31
            | (clear - Hain; lia) | (clear - Hinr; lia) | (clear - HAbr HPh; lia)
            | (clear - HAbr Hsep_in Hdl; lia)]. }
  intros c3 HA3x.
  destruct (ASTA_unpack RT Σc _ _ c3 HA3x) as (ms3 & (m2 & -> & GH2 & ZS2 & RB2 & MU2 & WM2 & MI2) & HA3).
  clear HA3x.
  (* the two stores as one change of memory since VP_F *)
  assert (MU02 : munch [(A + 136, A + 144); (Ab, Ab + 1)] mm m2).
  { eapply munch_trans.
    - eapply munch_weaken; [| exact MU1]. intros y Hy. cbn [outside] in Hy |- *. tauto.
    - eapply munch_weaken; [| exact MU2]. intros y Hy. cbn [outside] in Hy |- *. tauto. }
  assert (WM02 : wmono asegs mm m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
  assert (ART2 : ART RT Σc m2).
  { apply (ART_of_munch RT AF Σc m1 m2 _ lo ARTm1 LOWc MU2 WM2).
    apply wclient_cons; [| apply wclient_nil]. intros y Hy. right; right; left. exists inp, (zlen (b_data (g_in gv))).
    split; [exact INP| clear - Hy HAbr; lia]. }
  assert (MUo2 : munch ((lo, bv_unsigned sp) :: fp_of addr (owned (Some gv))) mm m2).
  { eapply munch_weaken; [| exact MU02]. intros y Hy. cbn [outside] in Hy. destruct Hy as [_ Ho].
    pose proof (outside_mem _ _ _ _ Hin_b Ho) as O1. pose proof (outside_mem _ _ _ _ Hin_c Ho) as O2.
    cbn [outside]. clear - O1 O2 HAbr. split; [lia| split; [lia| exact I]]. }
  assert (FR2 : rw_cells asegs m2 (bv_unsigned sp + -128) (vp_frame j0 j1 j2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { eapply (rw_cells_transport asegs _ mm m2); [exact FR1| exact MU02| exact WM02|].
    unfold vp_frame. cbn [cells_size csize Nat.add disjoint_from].
    clear - HAlo HPlo HAbr Hlo128. split; [lia| split; [lia| exact I]]. }
  unfold vp_frame in FR1.
  pose proof (stk_of_rw_cells asegs _ _ _ FR1) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 128) with 128 in Hsfr. replace (bv_unsigned sp + -128 + 128) with (bv_unsigned sp) in Hsfr by lia.
  destruct (vp_keep c s st m mm m2 lo sp tp (owned (Some g0)) (owned (Some gv)) Henv0 Henv1 Hfr1 Hsfr Hlo128 Hsp63 MUo2
              WM02 MI2) as [Henv2 Hfr2].
  pose proof (Lstk _ _ _ _ _ _ _ Henv2) as STK2. rewrite Esp in STK2.
  assert (Hec2 : errno_cellA m2).
  { apply (errno_munch mm m2 _ Hec1 MU02 WM02). cbn [disjoint_from].
    clear - HAseg HPseg HAbr. unfold TP_A, SEGTOP_A in *. split; [lia| split; [lia| exact I]]. }
  (* [in] at m2: next[size - 1] = 0 stored; the window *)
  assert (HinA2 : u8arr asegs m2 inp (gz_bytes (firstn (Z.to_nat (s_ain (g_strm gv) + g_size gv - 1)) (b_data (g_in gv))))).
  { eapply u8arr_transport; [exact HinA1| exact MU2| exact WM2|]. unfold gz_bytes. rewrite length_map, length_firstn.
    cbn [disjoint_from]. clear - EAb Hk. unfold zlen in *. split; [lia| exact I]. }
  assert (HinC2 : u8arr asegs m2 (Ab + 1)
                    (gz_bytes (skipn (Z.to_nat (s_ain (g_strm gv) + g_size gv - 1 + 1)) (b_data (g_in gv))))).
  { eapply u8arr_transport; [exact HinC1| exact MU2| exact WM2|]. cbn [disjoint_from]. split; [lia| exact I]. }
  assert (Hin2 : u8arr asegs m2 inp (gz_bytes (lset1 (b_data (g_in gv)) (s_ain (g_strm gv) + g_size gv - 1) 0))).
  { apply (vp_inb_join m2 inp (b_data (g_in gv)) (s_ain (g_strm gv) + g_size gv - 1) Hk HinA2).
    - replace (inp + (s_ain (g_strm gv) + g_size gv - 1)) with Ab by (clear - EAb; lia). exact RB2.
    - replace (inp + (s_ain (g_strm gv) + g_size gv - 1) + 1) with (Ab + 1) by (clear - EAb; lia). exact HinC2. }
  destruct (vp_in_before m2 inp (b_data (g_in gv)) (s_ain (g_strm gv)) (g_size gv) (proj1 Hav) Hsz1 Hfit2 Hin2)
    as (HinF2 & HW2 & HinS2).
  (* vsnprintf's contract at this call: the window [in + avail_in, + size), what it keeps *)
  set (Kx := (A, A + GZ_STATE_SIZE) :: fp_of addr (zf_rest dblocks iblocks gv)
             ++ [(inp, inp + s_ain (g_strm gv));
                 (inp + s_ain (g_strm gv) + g_size gv, inp + 2 * g_size gv)]).
  assert (LW : zlen (lsub (b_data (g_in gv)) (s_ain (g_strm gv)) (g_size gv - 1) ++ [0]) = g_size gv).
  { rewrite zlen_app_c3, zlen_lsub_c3 by (clear - Hav Hsz31 Hdl; lia). change (zlen [0]) with 1. lia. }
  assert (HinO : exists p k, In (p, k) (owned (Some gv)) /\ addr p <= inp + s_ain (g_strm gv)
                             /\ inp + s_ain (g_strm gv) + g_size gv <= addr p + k).
  { exists qin, (zlen (b_data (g_in gv))). split; [rewrite Eow; right; left; reflexivity|]. rewrite <- Einp.
    clear - Hav Hdl. lia. }
  assert (DJ : disj_all [(inp + s_ain (g_strm gv), inp + s_ain (g_strm gv) + g_size gv)] Kx).
  { unfold disj_all, Kx. apply Forall_cons.
    { cbn [disjoint_from fst snd]. unfold GZ_STATE_SIZE. clear - Hsep_in Hav Hsz31. split; [lia | exact I]. }
    apply Forall_app. split.
    - apply Forall_forall. intros iv Hiv.
      pose proof (zf_rest_sep _ _ _ gv qin iv Hsz Epin Hdisj Hiv) as D. cbn [disjoint_from] in D |- *.
      rewrite <- Einp in D. clear - D Hav Hdl. split; [lia| exact I].
    - apply Forall_cons; [cbn [disjoint_from fst snd]; clear - Hav Hsz31; split; [lia | exact I] |].
      apply Forall_cons; [cbn [disjoint_from fst snd]; clear - Hav Hsz31; split; [lia | exact I] |].
      apply Forall_nil. }
  assert (KO : Forall (fun iv => exists p k, In (p, k) (owned (Some gv)) /\ addr p <= fst iv
                                             /\ snd iv <= addr p + k) Kx).
  { unfold Kx. apply Forall_cons.
    - exists (g_self gv), GZ_STATE_SIZE. split; [rewrite Eow; left; reflexivity|]. cbn [fst snd]. rewrite <- Hfile. lia.
    - apply Forall_app. split.
      + apply Forall_forall. intros iv Hiv. unfold fp_of in Hiv. apply in_map_iff in Hiv as ([p k] & <- & Hin).
        exists p, k. split; [| cbn [fst snd]; lia]. rewrite Eow. right. right. exact Hin.
      + apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]];
          exists qin, (zlen (b_data (g_in gv)));
          (split; [rewrite Eow; right; left; reflexivity|]); cbn [fst snd]; rewrite <- Einp; clear - Hav Hdl Hsz31; lia. }
  pose proof (HVSN (owned (Some gv)) (inp + s_ain (g_strm gv)) (g_size gv) Fm VA
                (lsub (b_data (g_in gv)) (s_ain (g_strm gv)) (g_size gv - 1) ++ [0]) fmt slots args out Kx
                ltac:(clear - Hsz31; lia) LW Hgv Hol Hsh Hpl HinO DJ KO) as HV.
  rewrite gret_mret in HV. unfold call_contract_A in HV.
  assert (AB2 : forall x : word, bv_unsigned sp <= bv_unsigned x -> m2 x = m x).
  { intros x Hx. eapply Labove; [exact Hfr2| exact Hx|]. unfold ERRNO_IV. cbn [outside]. split; [| exact I].
    clear - Hx HTPl Hlo128. unfold TP_A in *. lia. }
  eapply (implMA_pure_seq nstep Hnobs out st).
  { refine (HV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c st lo Σc (pin PMc mo0) c3
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA3).
    - exact (conj Henv2 (conj Htp (conj Hlive1 (conj Hcl1 (conj Hcf1 Hbd1))))).
    - split; [exact HW2|]. split; [reflexivity|]. split; [reflexivity|].
      pose proof Hva as (_ & HVA & _).
      split; [exact (vp_fmt_keep m m2 Fm VA fmt (bv_unsigned sp) Hfmt HVA AB2)|].
      split; [reflexivity|]. split; [reflexivity|].
      exact (vp_vargs_keep m m2 (bv_unsigned sp) (bv_unsigned (wz (bv_unsigned sp + -128))) VA slots args Hva AB2
               ltac:(rewrite Esp; lia)).
    - apply (vp_bs Σ Σc m m2 sp Fm VA _ _ fmt slots args HART ART2 SP1 VS1 ltac:(clear - Hsp0 Hlo128; lia) Hfmt Hva
               Hlit HBs).
      intros _. split.
      + pose proof (af_acc_live RT AF Σc m2 _ _ ART2 INP) as (_ & Hacc).
        apply (acc_sub asegs m2 inp (zlen (b_data (g_in gv)))); [exact Hacc | clear - Hav; lia | clear - Hav Hdl; lia].
      + left. exists inp, (zlen (b_data (g_in gv))). split; [exact INP| clear - Hav Hdl; lia].
    - rewrite Esp. clear - Hlo Hvsn_stk. lia.
    - rewrite Esp. exact E16.
    - exact Hfc.
    - exact (pin_fdfs_only PMc mo0 Hfdo).
    - exact (pin_mat_stable PMc mo0 Hms).
    - exact ART2.
    - split; [rewrite Esp; exact STK2|]. split; [exact LOWc|].
      split; [rewrite Esp; unfold RT_STACK; clear - Hlo Hstk_rt; lia|]. split; [rewrite Esp; clear - Htop; lia|].
      rewrite Esp. exact E16.
    - rewrite Esp, (rt_ceil_vsh RT Σ Σc VS1). clear - Hceil. lia.
    - rewrite FRS1. clear - Hfk. lia.
    - clear - CR Hcr PhiNn OLn. lia.
    - change (Z.of_nat 0) with 0. clear - LVM. lia. }
  (* vsnprintf's return: the model's handle [g3] at the new memory *)
  intros c4 (Σ' & HA4 & Hfr' & Hcr' & Hsp0' & Hvsh' & Hlv' & Hlk').
  destruct (asta_eq RT Σ' _ _ c4 HA4) as (ms4 & (Hpost & Haft) & HA4e). clear HA4.
  destruct Hpost as (u0 & u1 & u2 & b0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & F3 & fc3 & m3 &
                     -> & Hfc3 & (Henv3 & _ & Hlive3 & Hcl3 & Hcf3 & Hbd3) & Hfr23 & Hkp3 & (Ea0 & HW3)).
  destruct Haft as (ART3 & MI3 & STK3). rewrite Esp in STK3. cbn [ms_mem] in ART3, MI3, STK3.
  rewrite gzw_wz in Ea0. subst b0.
  replace (ret_pc (wz VP_RV)) with (wz VP_RV) in HA4e by (symmetry; apply ret_pc_even; unfold VP_RV; lia).
  set (X := firstn (Z.to_nat (Z.min (zlen out) (g_size gv - 1))) out ++ [0]) in *.
  set (inb2 := lput (lset1 (lset1 (b_data (g_in gv)) (s_ain (g_strm gv) + g_size gv - 1) 0) (s_ain (g_strm gv)) 0)
                 (s_ain (g_strm gv)) X) in *.
  set (g3 := set_inb inb2 (set_src (SrcIn 0) gv)) in *.
  assert (LXf : zlen (firstn (Z.to_nat (Z.min (zlen out) (g_size gv - 1))) out) = Z.min (zlen out) (g_size gv - 1))
    by (apply zlen_firstn_c3; clear - Hout0 Hsz1; lia).
  assert (LX : zlen X = Z.min (zlen out) (g_size gv - 1) + 1).
  { unfold X. rewrite zlen_app_c3, LXf. change (zlen [0]) with 1. reflexivity. }
  assert (LX1 : 1 <= zlen X <= g_size gv) by (clear - LX Hout0 Hsz1; lia).
  assert (Zinb : zlen inb2 = zlen (b_data (g_in gv))).
  { assert (Z5 : zlen (lset1 (b_data (g_in gv)) (s_ain (g_strm gv) + g_size gv - 1) 0) = zlen (b_data (g_in gv)))
      by (apply zlen_lset1_c3; exact Hk).
    assert (Z4 : zlen (lset1 (lset1 (b_data (g_in gv)) (s_ain (g_strm gv) + g_size gv - 1) 0) (s_ain (g_strm gv)) 0)
                 = zlen (b_data (g_in gv))) by (rewrite zlen_lset1_c3 by (clear - Z5 Hav Hsz31 Hdl; lia); exact Z5).
    unfold inb2. rewrite zlen_lput_c3 by (clear - Z4 LX1 Hav Hdl; lia). exact Z4. }
  assert (HinF3 : u8arr asegs m3 inp (gz_bytes (firstn (Z.to_nat (s_ain (g_strm gv))) (b_data (g_in gv))))).
  { apply (u8arr_agree asegs m2 m3 _ _ HinF2).
    eapply keeps_agree_iv; [exact Hkp3| unfold Kx; right; apply in_or_app; right; left; reflexivity
                           | cbn [fst snd]; lia|].
    cbn [fst snd]. rewrite gz_bytes_length_c3, length_firstn. clear - Hav Hdl. unfold zlen in *. lia. }
  assert (HinS3 : u8arr asegs m3 (inp + s_ain (g_strm gv) + g_size gv)
                    (gz_bytes (skipn (Z.to_nat (s_ain (g_strm gv) + g_size gv)) (b_data (g_in gv))))).
  { apply (u8arr_agree asegs m2 m3 _ _ HinS2).
    eapply keeps_agree_iv; [exact Hkp3| unfold Kx; right; apply in_or_app; right; right; left; reflexivity
                           | cbn [fst snd]; lia|].
    cbn [fst snd]. rewrite gz_bytes_length_c3, length_skipn. clear - Hav Hdl Hsz31. unfold zlen in *. lia. }
  pose proof (vp_in_after m3 inp (b_data (g_in gv)) X (s_ain (g_strm gv)) (g_size gv) (proj1 Hav) Hsz1 Hfit2 LX1
                HinF3 HW3 HinS3) as Hin3.
  (* the state block, kept *)
  assert (Hblk : agree_on m2 m3 A GZ_STATE_SIZE).
  { eapply keeps_agree_iv; [exact Hkp3| unfold Kx; left; reflexivity| cbn [fst snd]; lia| cbn [fst snd]; lia]. }
  pose proof GH2 as GH2u. unfold head_cells, gz_head in GH2u.
  pose proof ZS2 as ZS2u. unfold zs_head in ZS2u.
  pose proof (rw_cells_agree asegs m2 m3 _ _ GH2u
                ltac:(intros x Hx; apply Hblk; cbn in Hx; unfold GZ_STATE_SIZE; lia)) as GH3.
  pose proof (rw_cells_agree asegs m2 m3 _ _ ZS2u
                ltac:(intros x Hx; apply Hblk; cbn in Hx; unfold GZ_STATE_SIZE; lia)) as ZS3.
  assert (K02 : keeps asegs (zf_rest_ivs addr dblocks iblocks gv) mm m2).
  { eapply zf_hzin_keeps; [exact Hsz| exact Epin| exact Hdisj| | exact WM02].
    eapply munch_weaken; [| exact MU02]. intros y Hy. cbn [outside] in Hy |- *.
    rewrite <- Hfile, <- Einp in Hy. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hy. destruct Hy as (Hy1 & Hy2 & _).
    clear - Hy1 Hy2 HAbr. split; [lia| split; [lia| exact I]]. }
  assert (K23 : keeps asegs (zf_rest_ivs addr dblocks iblocks gv) m2 m3).
  { eapply keeps_sub; [exact Hkp3|]. apply not_outside_sub. unfold zf_rest_ivs. apply Forall_cons.
    - exists (A, A + GZ_STATE_SIZE). split; [unfold Kx; left; reflexivity|].
      cbn [fst snd]. rewrite <- Hfile. unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB. lia.
    - apply Forall_forall. intros iv Hiv. exists iv. split; [| lia]. unfold Kx. right. apply in_or_app. left.
      exact Hiv. }
  pose proof (keeps_trans asegs _ _ _ _ K02 K23) as K03.
  assert (Hf3 : gz_fields addr g3 inp outp nxt start skip inp no how eof past rst ao).
  { refine (conj Q1 (conj Q2 (conj Q3 (conj Q4 (conj Q5 (conj Q6 (conj _ (conj Q8
              (gv_f9 g3 inp eq_refl Hsz ltac:(unfold zlen; lia)))))))))). intros _. change (inp = inp + 0). lia. }
  assert (Hrel3 : GzRel.gz_rel asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m3 (addr (g_self gv)) g3).
  { eapply (gz_rel_zin asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri
             mm m3 gv g3 nxt inp outp start skip ni inp no ti to how eof past rst ao pad0 pad1 p1 p2
             nxt start skip no how eof past rst ao).
    - exact Hsz.
    - exact Hfld.
    - exact Hmem.
    - rewrite <- Hfile. exact Hz.
    - exact Hdisj.
    - exact Hrng.
    - exact K03.
    - rewrite <- Hfile. exact GH3.
    - rewrite <- Hfile. unfold GZ_OFF_STRM. exact ZS3.
    - exact Hf3.
    - exact Hin3.
    - intros _. exists 0. split; [reflexivity|]. split; [lia|].
      change (0 + s_ain (g_strm gv) <= zlen inb2). rewrite Zinb. clear - Hav Hdl. lia.
    - reflexivity.
    - reflexivity.
    - exact Zinb.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity. }
  assert (Hgok3 : gz_ok g3) by exact (vp_ok_inb _ inb2 (gv_ok_src gv (SrcIn 0) Hgok) Zinb).
  assert (Hgzf3 : gzf st m3 A (Some g3)).
  { split; [split; [exact Hfile| rewrite Hfile; exact Hrel3]|].
    intros g' E. injection E as <-. split; [exact Hgok3| split; [exact Hnz| exact Hhi]]. }
  assert (EO3 : owned (Some g3) = owned (Some gv)) by exact (vp_owned_inb (set_src (SrcIn 0) gv) inb2 Zinb).
  assert (Hfr3 : frame c s st m m3 sp ERRNO_IV).
  { exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr2 (Lmono _ _ _ _ _ sp _ [] ERRNO_IV Hfr23 ltac:(rewrite Esp; lia)
                                          (fun _ _ => I))). }
  assert (FR3 : rw_cells asegs m3 (bv_unsigned sp + -128) (vp_frame j0 j1 j2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (rw_cells_agree_nw asegs m2 m3 _ _ FR2). intros y Hy. eapply Labove; [exact Hfr23| rewrite Esp; lia| exact I]. }
  pose proof (vp_errno_frame _ _ _ _ _ _ Hfr23 Hec2) as Hec3.
  assert (Hapi3 : api_ok (Some g3)).
  { apply api_of_wA; [exact Hmwv| exact Hfreshv| exact Hmsgv| exact Houtv| intros _; exists 0; reflexivity
                     | intros Hs Ha; pose proof (Hroomv Hs Ha) as R; rewrite (Hflatv Ha) in R; exact R
                     | intros _; reflexivity| exists 0; reflexivity| exact Hszwv]. }
  assert (HW3v : VPI 0 Σ Σ' c s st m m3 lo sp tp g0 g3 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  { unfold VPI, VPG. rewrite <- EA, EO3.
    split; [exact (conj Henv3 (conj Htp (conj Hlive3 (conj Hcl3 (conj Hcf3 Hbd3)))))|].
    split; [exact Hfr3|]. split; [exact Hgzf3|]. split; [exact ART3|]. split; [exact MI3|]. split; [exact STK3|].
    split; [exists j0, j1, j2; exact FR3|].
    split; [rewrite Hfr'; exact FRS1|]. split; [rewrite Hsp0'; exact SP1|]. split; [rewrite Hvsh'; exact VS1|].
    split; [exact (live_keep_trans _ _ _ _ _ _ _ LK1 Hlk')|].
    split; [exact Hapi3|]. split; [exact Emd1|]. split; [exact Hmw0|]. split; [exact Efd1|].
    split; [exact Hu1|]. split; [exact Hx1|]. split; [exact Hwr1|].
    split; [| exact Hec3].
    intros Hq0 gq Eq Hm. injection Eq as <-. exact (Hszk1 Hq0 gv eq_refl Hm). }
  assert (INA3 : In (A, 248) (rt_live RT Σ')).
  { rewrite Forall_forall in Hlive3. pose proof (Hlive3 _ (or_introl eq_refl)) as Xl. cbn [fst snd] in Xl.
    rewrite <- Hfile in Xl. exact Xl. }
  assert (LOW3 : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite Hsp0'; exact LOWc).
  assert (CR3 : rt_credit RT Σ - CP + (gz_PhiN C KC phi gv + (C + KC) * zlen out) <= rt_credit RT Σ')
    by (clear - CR Hcr'; lia).
  assert (LV3 : (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGzvprintf)%nat) by (clear - LV Hlv'; lia).
  assert (CRb3 : rt_credit RT Σ - CP + cr_backo C KC phi (Some g3) <= rt_credit RT Σ').
  { rewrite (cr_backo_write C KC phi g3 Hmwv). rewrite <- (cr_backN_skp0 C KC phi g3 Hskp).
    change (cr_backN C KC phi g3) with (gz_PhiN C KC phi gv). clear - CR3 OLn. lia. }
  assert (HU0 : 0 <= 0 <= GzPrintf.SN_TEXT_MAX) by (unfold GzPrintf.SN_TEXT_MAX; lia).
  assert (Hv0 : - 2 ^ 63 <= 0 < 2 ^ 63) by lia.
  (* the window's last byte: the text's NUL when it fills the window, else the NUL stored first *)
  assert (Elast : zlen out < g_size gv -> lget inb2 (s_ain (g_strm gv) + g_size gv - 1) = 0).
  { intros Hl.
    assert (Einb : inb2 = firstn (Z.to_nat (s_ain (g_strm gv))) (b_data (g_in gv))
                          ++ lput (lsub (b_data (g_in gv)) (s_ain (g_strm gv)) (g_size gv - 1) ++ [0]) 0 X
                          ++ skipn (Z.to_nat (s_ain (g_strm gv) + g_size gv)) (b_data (g_in gv)))
      by (unfold inb2; apply inb2_split_c3; [exact (proj1 Hav)| exact Hsz1| exact Hfit2| exact LX1]).
    rewrite Einb. rewrite lget_app_r_c3 by (rewrite zlen_firstn_c3 by (clear - Hav Hdl; lia); clear - Hsz1; lia).
    rewrite zlen_firstn_c3 by (clear - Hav Hdl; lia).
    replace (s_ain (g_strm gv) + g_size gv - 1 - s_ain (g_strm gv)) with (g_size gv - 1) by lia.
    rewrite lget_app_l_c3 by (rewrite zlen_lput_c3 by (clear - LW LX1; lia); clear - LW Hsz1; lia).
    apply win_last_c3; [exact LW | exact Hsz1 | | exact (proj2 LX1) | ].
    + pose proof (lget_last_c3 (lsub (b_data (g_in gv)) (s_ain (g_strm gv)) (g_size gv - 1)) 0) as E.
      rewrite (zlen_lsub_c3 (b_data (g_in gv)) (s_ain (g_strm gv)) (g_size gv - 1) (proj1 Hav)
                 ltac:(clear - Hsz1; lia) ltac:(clear - Hfit2; lia)) in E. exact E.
    + intros EX. unfold X.
      transitivity (lget (firstn (Z.to_nat (Z.min (zlen out) (g_size gv - 1))) out ++ [0])
                         (zlen (firstn (Z.to_nat (Z.min (zlen out) (g_size gv - 1))) out))).
      * f_equal. clear - LXf LX EX. lia.
      * apply lget_last_c3. }
  destruct (Z.eq_dec (zlen out) 0) as [L0|L0].
  - (* nothing printed: 0 *)
    replace ((zlen out =? 0) || (zlen out <? 0) || (zlen out >=? g_size gv)
             || negb (lget inb2 (s_ain (g_strm gv) + g_size gv - 1) =? 0)) with true
      by (symmetry; rewrite (proj2 (Z.eqb_eq _ _) L0); reflexivity).
    rewrite gret_mret.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' (fun _ => True) (cfg_model c4) _ _ c4 mat_stable_true
              (asta_pin RT Σ' _ _ c4 HA4e)).
    { intros ms <-. rewrite L0. eapply (vp_w10z A); first [exact HAp0 | exact HA8 | exact HAh | exact MI3]. }
    intros c5 HA5x. destruct (ASTA_unpack RT Σ' _ _ c5 HA5x) as (ms5 & -> & HA5). clear HA5x.
    subst A.
    eapply (vp_finish CP 0 0 Σ Σ' c s st m m3 lo g0 g3 (fun _ => True) (cfg_model c4) c5);
      [exact mat_stable_true| exact Henv0| exact HW3v| exact HU0| exact Hv0| exact CRb3| exact LV3| exact Hfc3
      | exact Hlo128| exact Hsp63| exact HA5].
  - destruct (Z_lt_le_dec (zlen out) (g_size gv)) as [Hl|Hbig].
    + (* the text fit: avail_in += len, x.pos += len, the second vacate *)
      replace ((zlen out =? 0) || (zlen out <? 0) || (zlen out >=? g_size gv)
               || negb (lget inb2 (s_ain (g_strm gv) + g_size gv - 1) =? 0)) with false
        by (symmetry; rewrite (proj2 (Z.eqb_neq _ _) L0), (proj2 (Z.ltb_ge _ _) Hout0), Z.geb_leb,
              (proj2 (Z.leb_gt _ _) Hl), (Elast Hl); reflexivity).
      set (g4 := set_pos (x_pos (g_x gv) + zlen out) (set_ain (s_ain (g_strm gv) + zlen out) g3)).
      assert (Hlen31 : 0 < zlen out < 2 ^ 31) by (clear - L0 Hout0 Hl Hsz31; lia).
      assert (INP3 : In (inp, zlen (b_data (g_in gv))) (rt_live RT Σ')).
      { pose proof Hlive3 as L. cbv beta in L. rewrite Eow in L.
        pose proof (Forall_inv (Forall_inv_tail L)) as Xl. cbn [fst snd] in Xl. rewrite <- Einp in Xl. exact Xl. }
      destruct (vp_shadow Σ' m3 inp (zlen (b_data (g_in gv))) Ab ART3 INP3 HAbr ltac:(clear - HAbr Hinr; lia))
        as (bs3 & HBs3 & SBs3).
      assert (Hk3 : 0 <= s_ain (g_strm gv) + g_size gv - 1 < zlen inb2) by (rewrite Zinb; exact Hk).
      destruct (vp_inb_split m3 inp inb2 (s_ain (g_strm gv) + g_size gv - 1) Hk3 Hin3) as (_ & HB3 & _).
      rewrite (Elast Hl) in HB3.
      replace (inp + (s_ain (g_strm gv) + g_size gv - 1)) with Ab in HB3 by (clear - EAb; lia).
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' (fun _ => True) (cfg_model c4) _ _ c4 mat_stable_true
                (asta_pin RT Σ' _ _ c4 HA4e)).
      { intros ms <-.
        eapply (vp_w10a RT AF A) with (seek := g_seek gv) (Ab := Ab) (b := bs3);
          first [exact HAp0 | exact HA8 | exact HAh | exact ART3 | exact INA3 | exact GH3 | exact HBs3 | exact SBs3
                | exact HB3 | exact MI3 | exact EAb | exact Hlen31 | exact Hsz31 | exact Hl
                | (clear - Hinr Hav; lia) | (clear - HAbr HPh; lia)]. }
      intros c5 HA5x. destruct (ASTA_unpack RT Σ' _ _ c5 HA5x) as (ms5 & (b1' & b2' & ->) & HA5). clear HA5x.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' (fun _ => True) (cfg_model c4) _ _ c5 mat_stable_true HA5).
      { intros ms <-.
        eapply (vp_w11 RT AF A) with (seek := g_seek gv) (lo := lo);
          first [exact HAp0 | exact HA8 | exact HAh | exact ART3 | exact LOW3 | exact INA3 | exact GH3 | exact ZS3
                | exact MI3 | exact Hlen31
                | (clear - Hav Hsz31; lia)
                | (clear - Hpos; unfold POS_MAX in Hpos; lia)
                | (pose proof (Hroom g0 eq_refl) as Hr0; unfold gz_used, gz_skp in *;
                   clear - Hr0 Hu1 Hskp Hol; unfold POS_MAX in *; destruct (g_seek g0 =? 0), (g_seek gv =? 0); lia)]. }
      intros c6 HA6x.
      destruct (ASTA_unpack RT Σ' _ _ c6 HA6x) as (ms6 & (m4 & b1'' & -> & GH4 & ZS4 & MU4 & WM4 & MI4) & HA6).
      clear HA6x.
      (* the handle [g4] at the new memory, and the invariant with the slack [len] *)
      assert (ART4 : ART RT Σ' m4).
      { apply (ART_of_munch RT AF Σ' m3 m4 _ lo ART3 LOW3 MU4 WM4).
        apply wclient_cons; [| apply wclient_nil]. intros y Hy. right; right; left. exists A, 248.
        split; [exact INA3| clear - Hy; lia]. }
      assert (MUo4 : munch ((lo, bv_unsigned sp) :: fp_of addr (owned (Some g3))) m3 m4).
      { rewrite EO3. eapply munch_weaken; [| exact MU4]. intros y Hy. cbn [outside] in Hy. destruct Hy as [_ Ho].
        pose proof (outside_mem _ _ _ _ Hin_b Ho) as O1. cbn [outside]. clear - O1. split; [lia| exact I]. }
      assert (FR4 : rw_cells asegs m4 (bv_unsigned sp + -128)
                      (vp_frame j0 j1 j2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
      { eapply (rw_cells_transport asegs _ m3 m4); [exact FR3| exact MU4| exact WM4|].
        unfold vp_frame. cbn [cells_size csize Nat.add disjoint_from]. clear - HAlo Hlo128. split; [lia| exact I]. }
      assert (K34 : keeps asegs (zf_rest_ivs addr dblocks iblocks gv) m3 m4).
      { eapply zf_hzin_keeps; [exact Hsz| exact Epin| exact Hdisj| | exact WM4].
        eapply munch_weaken; [| exact MU4]. intros y Hy. cbn [outside] in Hy |- *.
        rewrite <- Hfile in Hy. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hy. destruct Hy as (Hy1 & _).
        clear - Hy1. split; [lia| exact I]. }
      pose proof (keeps_trans asegs _ _ _ _ K03 K34) as K04.
      assert (Hin4 : u8arr asegs m4 inp (gz_bytes inb2)).
      { eapply u8arr_transport; [exact Hin3| exact MU4| exact WM4|]. unfold gz_bytes. rewrite length_map.
        cbn [disjoint_from]. pose proof Zinb as Zi. clear - Hsep_in Hdl Zi. unfold zlen in *. split; [lia| exact I]. }
      assert (Hf4 : gz_fields addr g4 inp outp nxt start skip inp no how eof past rst ao).
      { refine (conj Q1 (conj Q2 (conj Q3 (conj Q4 (conj Q5 (conj Q6 (conj _ (conj Q8
                  (gv_f9 g4 inp eq_refl Hsz ltac:(unfold zlen; lia)))))))))). intros _. change (inp = inp + 0). lia. }
      assert (Hrel4 : GzRel.gz_rel asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m4 (addr (g_self gv)) g4).
      { eapply (gz_rel_zin asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri
                 mm m4 gv g4 nxt inp outp start skip ni inp no ti to how eof past rst ao pad0 pad1 p1 p2
                 nxt start skip no how eof past rst ao).
        - exact Hsz.
        - exact Hfld.
        - exact Hmem.
        - rewrite <- Hfile. exact Hz.
        - exact Hdisj.
        - exact Hrng.
        - exact K04.
        - rewrite <- Hfile. exact GH4.
        - rewrite <- Hfile. unfold GZ_OFF_STRM. exact ZS4.
        - exact Hf4.
        - exact Hin4.
        - intros _. exists 0. split; [reflexivity|]. split; [lia|].
          change (0 + (s_ain (g_strm gv) + zlen out) <= zlen inb2). rewrite Zinb. clear - Hav Hdl Hl. lia.
        - reflexivity.
        - reflexivity.
        - exact Zinb.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity. }
      assert (Hxp4 : - POS_MAX <= x_pos (g_x gv) + zlen out <= POS_MAX).
      { pose proof (Hroom g0 eq_refl) as Hr0. unfold gz_used, gz_skp in *.
        clear - Hr0 Hu1 Hskp Hol Hpos Hout0. unfold POS_MAX in *.
        destruct (g_seek g0 =? 0), (g_seek gv =? 0); lia. }
      assert (Hgok4 : gz_ok g4).
      { exact (vp_ok_cp (set_src (SrcIn 0) gv) inb2 (s_ain (g_strm gv) + zlen out) (x_pos (g_x gv) + zlen out)
                 (gv_ok_src gv (SrcIn 0) Hgok) Zinb ltac:(clear - Hav Hsz31 Hlen31; lia) Hxp4). }
      assert (Hgzf4 : gzf st m4 A (Some g4)).
      { split; [split; [exact Hfile| rewrite Hfile; exact Hrel4]|].
        intros g' E. injection E as <-. split; [exact Hgok4| split; [exact Hnz| exact Hhi]]. }
      assert (Hwp4 : vp_wpart g4).
      { split; [split; [intros E; exfalso; exact (Hsz E)| exact (proj2 Hfreshv)]|].
        split; [exact Hmsgv|]. split; [exact Houtv|]. split; [intros _; exists 0; reflexivity|].
        split; [exists 0; reflexivity|]. split; [exact Hszwv| intros _; reflexivity]. }
      assert (HW4 : VPG (vp_wpart g4) (zlen out) Σ Σ' c s st m m4 lo sp tp g0 g4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
      { subst A.
        apply (vp_step (api_ok (Some g3)) (vp_wpart g4) 0 (zlen out) Σ Σ' c s st m m3 m4 lo sp tp g0 g3 g4 ra s0 s1 s2
                 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j1 j2 Henv0 HW3v Hlo128 Hsp63 HTPl MUo4 WM4 MI4 ART4 FR4 eq_refl Hgzf4
                 Hwp4 eq_refl eq_refl).
        - unfold gz_used in Hu1 |- *. change (x_pos (g_x g4)) with (x_pos (g_x gv) + zlen out).
          change (g_seek g4) with (g_seek gv). change (g_skip g4) with (g_skip gv).
          clear - Hu1. destruct (g_seek gv =? 0); lia.
        - change (x_pos (g_x g0) <= x_pos (g_x gv) + zlen out). clear - Hx1 Hout0. lia.
        - apply (sz_keep_trans _ _ _ Hszk1).
          apply sz_keep_of; [reflexivity| intros _; reflexivity| intros E; exfalso; exact (Hsz E)|].
          change (x_pos (g_x gv) <= x_pos (g_x gv) + zlen out). clear - Hout0. lia. }
      assert (CR4 : rt_credit RT Σ - CP + cr_compN C KC phi g4 <= rt_credit RT Σ').
      { assert (Ei : gz_ind g4 = 1).
        { unfold gz_ind. change (s_ain (g_strm g4)) with (s_ain (g_strm gv) + zlen out).
          destruct (Z.eqb_spec (s_ain (g_strm gv) + zlen out) 0) as [E|E]; [clear - E Hav Hlen31; lia| reflexivity]. }
        pose proof (gz_ind_range gv) as P2.
        unfold cr_compN, gz_PhiN in CR3 |- *. rewrite Ei.
        change (gz_phi phi g4) with (gz_phi phi gv). change (s_ain (g_strm g4)) with (s_ain (g_strm gv) + zlen out).
        clear - CR3 P2 HC HKC Hlen31. nia. }
      subst A.
      eapply (vp_vac CP (zlen out) Σ Σ' c s st m m4 lo g0 g4 (fun _ => True) (cfg_model c4) c6);
        [exact fdfs_only_true| exact mat_stable_true| exact Henv| exact HART| exact Hcall| exact Hlo| exact Hsp
        | exact Hceil| exact Hfk| exact Hcr| exact HW4| (clear - Hlen31 Hol; lia)| exact Hsz
        | (change (s_ain (g_strm gv) + zlen out <> 0); clear - Hav Hlen31; lia)
        | (change (s_ain (g_strm gv) + zlen out < 2 ^ 31); clear - Hav Hl Hszwv Hwant Hsz; lia)
        | exact Hskp| exact CR4| (clear - LVM Hlv'; lia)| exact LV3| exact Hfc3| exact HA6].
    + (* the text did not fit: 0 *)
      replace ((zlen out =? 0) || (zlen out <? 0) || (zlen out >=? g_size gv)
               || negb (lget inb2 (s_ain (g_strm gv) + g_size gv - 1) =? 0)) with true
        by (symmetry; rewrite (proj2 (Z.eqb_neq _ _) L0), (proj2 (Z.ltb_ge _ _) Hout0),
              (proj2 (Z.geb_le _ _) Hbig); reflexivity).
      rewrite gret_mret.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' (fun _ => True) (cfg_model c4) _ _ c4 mat_stable_true
                (asta_pin RT Σ' _ _ c4 HA4e)).
      { intros ms <-.
        eapply (vp_w10b RT AF A) with (seek := g_seek gv);
          first [exact HAp0 | exact HA8 | exact HAh | exact ART3 | exact INA3 | exact GH3 | exact MI3 | exact Hsz31
                | exact Hbig | (clear - L0 Hout0 Hol; unfold GzPrintf.SN_TEXT_MAX in Hol; lia)]. }
      intros c5 HA5x. destruct (ASTA_unpack RT Σ' _ _ c5 HA5x) as (ms5 & (b1' & ->) & HA5). clear HA5x.
      subst A.
      eapply (vp_finish CP 0 0 Σ Σ' c s st m m3 lo g0 g3 (fun _ => True) (cfg_model c4) c5);
        [exact mat_stable_true| exact Henv0| exact HW3v| exact HU0| exact Hv0| exact CRb3| exact LV3| exact Hfc3
        | exact Hlo128| exact Hsp63| exact HA5].
Qed.

(** The model after the first vacate (its result [gv], its flag [vr]): the stalled-write arm, the error test, the
    formatting. *)
Definition vp_after (gv : G) (vr : bool) (fmt : list Z) (args : list gz_arg) : M St (option G * Z) :=
  if negb (g_err gv =? Z_OK) && vr && negb (g_again gv =? 0) then
    gbind gops (gz_error gops gv Z_BUF_ERROR (Some msg_stalled_printf)) (fun gb => gret gops (Some gb, g_err gb))
  else if negb (g_err gv =? Z_OK) && (g_again gv =? 0) then gret gops (Some gv, g_err gv)
  else vp_body gv fmt args.

(** From the error test [VP_E] after the first vacate (the flag false): an error with no EAGAIN pending returns
    the handle's err; otherwise [vp_from_f]. *)
Lemma vp_from_e : forall (CP : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm : mem) (lo : Z) (g0 gv : G)
    (fmt : list Z) (args : list gz_arg) (slots : list word) (out : list Z) (Fm VA : Z)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (rr t0 t1 t2 a0 a1 a2 a3 a4 a7 x11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  fdfs_only PMc -> mat_stable PMc ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g0)) sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo <= bv_unsigned sp - stack_of FGzvprintf -> bv_unsigned sp mod 16 = 0 ->
  bv_unsigned sp <= rt_ceil RT Σ -> (length (rt_frames RT Σ) + fk_of FGzvprintf <= FRAMES_MAX)%nat ->
  CP <= rt_credit RT Σ ->
  gz_room (Some g0) GzPrintf.SN_TEXT_MAX ->
  IcptSnA.fmt_inA asegs m Fm VA fmt -> GzPrintf.vargs asegs m (bv_unsigned sp) VA slots args ->
  IcptSnA.vsn_placeA Fm VA fmt slots args ->
  (IcptSnA.fmt_atA asegs Fm fmt -> exists L k, In (L, k) ACC_LITS /\ L <= Fm /\ Fm + zlen fmt + 1 <= L + k) ->
  Forall (fun '(B, n) => 0 < n -> acc asegs m B n /\ rng_class RT Σ B n)
    ((Fm, zlen fmt + 1) :: IcptSnA.str_bufs slots args) ->
  gvsnprintf gops fmt args = Some out -> IcptSnA.vsn_shapeA fmt args -> zlen out <= GzPrintf.SN_TEXT_MAX ->
  VPI 0 Σ Σc c s st m mm lo sp tp g0 gv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
  g_size gv <> 0 -> gz_skp gv = 0 ->
  rt_credit RT Σ - CP + (gz_PhiN C KC phi gv + (C + KC) * zlen out) <= rt_credit RT Σc ->
  Z.of_nat (length (rt_live RT Σc)) <= LIVE_MAX ->
  (length (rt_live RT Σc) <= length (rt_live RT Σ) + lv_of FGzvprintf)%nat ->
  frm0 fc ->
  ASTA RT Σc (pin PMc mo0)
    (eq (MS (mkR rr (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 (wz (addr (g_self g0) + 120)) (wz (addr (g_self g0)))
                 a0 a1 a2 a3 a4 (wz (addr (g_self g0) + 144)) (wz ((addr (g_self g0) + 136) ≫ 3 + SHB)) a7
                 (wz VA) (wz Fm) (wz 1) (wz (addr (g_self g0) + 40)) (wz (addr (g_self g0) + 136))
                 (wz (addr (g_self g0) + 48)) (wz ((addr (g_self g0) + 120) ≫ 3 + SHB)) (wz SHB)
                 (wz ((addr (g_self g0) + 40) ≫ 3 + SHB)) x11 t3 t4 t5 t6)
            F (wz VP_E) fc None mm (seg_rom asegs))) cf ->
  implMA asegs node nstep obsF (vp_after gv false fmt args) st
    (vp_Q CP Σ c s m lo (Some g0) (addr (g_self g0)) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf.
Proof.
  intros CP Σ Σc c s st m mm lo g0 gv fmt args slots out Fm VA PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
         s11 rr t0 t1 t2 a0 a1 a2 a3 a4 a7 x11 t3 t4 t5 t6 F fc
         Hfdo Hms Henv HART Hcall Hlo Hsp Hceil Hfk Hcr Hroom Hfmt Hva Hpl Hlit HBs Hgv Hsh Hol HW Hsz Hskp CR LVM LV
         Hfc HA.
  pose proof HW as ((Henv1 & Htp & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hgzf1 & ART1 & MI1 & STK1 & _
                    & FRS1 & SP1 & VS1 & LK1 & Hapi1 & Emd1 & Hmw0 & Efd1 & Hu1 & Hx1 & Hwr1 & Hszk1 & Hec1).
  pose proof Henv as (Henv0 & _).
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  unfold RT_STACK in Hstk_rt.
  assert (Hlo128 : lo + 128 <= bv_unsigned sp) by (clear - Hlo Hstk_rt; lia).
  assert (Hmwv : g_mode gv = GZ_WRITE) by (rewrite Emd1; exact Hmw0).
  pose proof Hgzf1 as Hgc. destruct Hgc as [[Hfile Hrel] Hok]. cbn in Hfile.
  destruct (Hok gv eq_refl) as [Hgok [Hnz Hhi]].
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  assert (OLn : 0 <= (C + KC) * zlen out) by (apply Z.mul_nonneg_nonneg; [clear - HC HKC; lia| unfold zlen; lia]).
  assert (INA : In (addr (g_self g0), 248) (rt_live RT Σc)).
  { rewrite Forall_forall in Hlive1. pose proof (Hlive1 _ (or_introl eq_refl)) as Xl. cbn [fst snd] in Xl.
    rewrite <- Hfile in Xl. exact Xl. }
  pose proof (af_live_range RT AF Σc mm _ _ ART1 INA) as (HAp0 & HAe & _).
  pose proof (af_sp0_range RT AF Σc mm ART1) as SP0R.
  pose proof (Halign _ _ _ _ _ _ _ Henv1) as HAL. inversion HAL as [|iv0 l0 HA8 _]. cbn [fst] in HA8.
  rewrite <- Hfile in HA8.
  assert (HAh : addr (g_self g0) + 248 < 2 ^ 47) by (clear - HAe SP0R; unfold USTACK_TOP, STACK_WIN in *; lia).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & _).
  destruct (vp_pads gv mm _ nxt inp outp start skip how eof past rst pad0 pad1 Hhead) as (LP0 & LP1 & HAG).
  unfold vp_after. rewrite Bool.andb_false_r. change (false && negb (g_again gv =? 0)) with false. cbv iota.
  destruct (negb (g_err gv =? Z_OK) && (g_again gv =? 0)) eqn:Eb.
  - (* an error and no EAGAIN pending: the handle's err *)
    apply andb_true_iff in Eb as [E1 E2]. apply negb_true_iff, Z.eqb_neq in E1. apply Z.eqb_eq in E2.
    rewrite E2 in HAG. rewrite gret_mret.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf Hms HA).
    { intros ms <-. eapply (vp_w8x RT AF (addr (g_self g0)));
        first [exact HAp0 | exact HA8 | exact HAh | exact ART1 | exact INA | exact Hhead | exact LP0 | exact LP1
              | exact HAG | exact MI1 | exact E1 | (clear - Herr; unfold in_int in Herr; lia)]. }
    intros c2 HA2x. destruct (ASTA_unpack RT Σc _ _ c2 HA2x) as (ms2 & (a1x & a2x & ->) & HA2). clear HA2x.
    eapply (vp_finish CP 0 (g_err gv) Σ Σc c s st m mm lo g0 gv PMc mo0 c2);
      [exact Hms| exact Henv0| exact HW| (unfold GzPrintf.SN_TEXT_MAX; lia)| (clear - Herr; unfold in_int in Herr; lia)
      | | exact LV| exact Hfc| exact Hlo128| exact Hsp63| exact HA2].
    rewrite (cr_backo_write C KC phi gv Hmwv). rewrite <- (cr_backN_skp0 C KC phi gv Hskp). unfold cr_backN.
    clear - CR OLn. lia.
  - (* no error, or an error with EAGAIN pending: the formatting *)
    assert (HN : g_err gv = 0 \/ g_again gv <> 0).
    { apply andb_false_iff in Eb as [E|E].
      - left. apply negb_false_iff, Z.eqb_eq in E. exact E.
      - right. apply Z.eqb_neq in E. exact E. }
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf Hms HA).
    { intros ms <-. eapply (vp_w8f RT AF (addr (g_self g0)));
        first [exact HAp0 | exact HA8 | exact HAh | exact ART1 | exact INA | exact Hhead | exact LP0 | exact LP1
              | exact HAG | exact MI1 | exact HN | (clear - Herr; unfold in_int in Herr; lia)
              | (clear - Hagain; unfold in_int in Hagain; lia)]. }
    intros c2 HA2x. destruct (ASTA_unpack RT Σc _ _ c2 HA2x) as (ms2 & (a0x & a1x & a2x & ->) & HA2). clear HA2x.
    exact (vp_from_f CP Σ Σc c s st m mm lo g0 gv fmt args slots out Fm VA PMc mo0 c2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7
             s8 s9 s10 s11 rr t0 t1 t2 a0x a1x a2x a3 a4 a7 x11 t3 t4 t5 t6 F fc Hfdo Hms Henv HART Hcall Hlo Hsp Hceil Hfk
             Hcr Hroom Hfmt Hva Hpl Hlit HBs Hgv Hsh Hol HW Hsz Hskp CR LVM LV Hfc HA2).
Qed.

(** The invariant after the walk spilled into gzvprintf's own frame (its three slots at sp - 128 .. sp - 104). *)
Lemma vp_spill : forall (U : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm m1 : mem) (lo : Z) (sp tp : word)
    (g0 g1 : G) (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (k0 k1 k2 : list byte),
  env c s m (owned (Some g0)) sp tp lo ->
  VPI U Σ Σc c s st m mm lo sp tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
  lo + 128 <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP -> TP_A < lo -> rt_sp0 RT Σc - STACK_WIN <= lo ->
  munch [(bv_unsigned sp + -128, bv_unsigned sp + -104)] mm m1 -> wmono asegs mm m1 -> mem_inv asegs m1 ->
  rw_cells asegs m1 (bv_unsigned sp + -128) (vp_frame k0 k1 k2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  VPI U Σ Σc c s st m m1 lo sp tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.
Proof.
  intros U Σ Σc c s st m mm m1 lo sp tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 k0 k1 k2
         Henv0 HW Hlo128 Htop HTP LOWc MU WM MI' FR'.
  pose proof HW as ((Henv1 & Htp & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hgzf1 & ART1 & MI1 & STK1 & _
                    & FRS1 & SP1 & VS1 & LK1 & Hapi1 & Emd1 & Hmw0 & Efd1 & Hu1 & Hx1 & Hwr1 & Hszk1 & Hec1).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  destruct (Hapi1 g1 eq_refl) as (Hsrc1 & _).
  assert (ART' : ART RT Σc m1).
  { apply (ART_of_munch RT AF Σc mm m1 _ lo ART1 LOWc MU WM).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP in *. lia. }
  assert (Hk0 : keeps asegs (fp_of addr (owned (Some g1))) mm m1).
  { apply (disj_all_keeps asegs _ _ mm m1 MU WM). unfold disj_all. apply Forall_forall. intros iv Hiv.
    unfold fp_of in Hiv. apply in_map_iff in Hiv as ([p k] & <- & Hin). rewrite Forall_forall in Hlive1.
    pose proof (Hlive1 _ Hin) as Hl. cbn [fst snd] in Hl |- *.
    pose proof (af_live_range RT AF Σc mm _ _ ART1 Hl) as (_ & He & _). cbn [disjoint_from].
    clear - He LOWc Hlo128. split; [lia| exact I]. }
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr (owned (Some g1))) mm m1).
  { eapply munch_weaken; [| exact MU]. intros y Hy. cbn [outside] in Hy. destruct Hy as [Hy _].
    cbn [outside]. clear - Hy Hlo128. split; [lia| exact I]. }
  exact (vp_step (api_ok (Some g1)) (api_ok (Some g1)) U U Σ Σc c s st m mm m1 lo sp tp g0 g1 g1 ra s0 s1 s2 s3 s4 s5 s6
           s7 s8 s9 s10 s11 k0 k1 k2 Henv0 HW Hlo128 Hsp63 HTP MUo WM MI' ART' FR' eq_refl
           (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st st mm m1 _ g1 Hgzf1 Hsrc1 Hk0)
           Hapi1 eq_refl eq_refl Hu1 Hx1 Hszk1).
Qed.

(** gz_comp by its contract once the buffers exist (GzWriteContractsA), for the inlined first vacate. *)
Variable pc_of : gz_fn -> Z.
Hypothesis Hpcc : pc_of FGz_comp = VP_GC.
Hypothesis Hstk_c : 128 + stack_of FGz_comp <= stack_of FGzvprintf.
Hypothesis HCOMP2 : gz_comp_stmt2A gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                      env frame cl_live cl_frames wr_ok RT nstep fk_of C KC phi.

(** The model from the first vacate on. *)
Definition vp_mid (g1 : G) (fmt : list Z) (args : list gz_arg) : M St (option G * Z) :=
  gbind gops (gz_vacate gops gfuel g1) (fun x => let '(gv, vr) := x in vp_after gv vr fmt args).

(** From [VP_V] (the buffers allocated, no seek pending; the handle [g1]): the inlined first vacate (nothing to
    vacate, or gz_comp by [HCOMP2] and next_in = in), then [vp_from_e].  The credit holds gz_comp's [KC]. *)
Lemma vp_from_v : forall (CP : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm : mem) (lo : Z) (g0 g1 : G)
    (fmt : list Z) (args : list gz_arg) (slots : list word) (out : list Z) (Fm VA : Z)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x4 x6 x7 x11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  fdfs_only PMc -> mat_stable PMc ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g0)) sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo <= bv_unsigned sp - stack_of FGzvprintf -> bv_unsigned sp mod 16 = 0 ->
  bv_unsigned sp <= rt_ceil RT Σ -> (length (rt_frames RT Σ) + fk_of FGzvprintf <= FRAMES_MAX)%nat ->
  CP <= rt_credit RT Σ ->
  gz_room (Some g0) GzPrintf.SN_TEXT_MAX ->
  IcptSnA.fmt_inA asegs m Fm VA fmt -> GzPrintf.vargs asegs m (bv_unsigned sp) VA slots args ->
  IcptSnA.vsn_placeA Fm VA fmt slots args ->
  (IcptSnA.fmt_atA asegs Fm fmt -> exists L k, In (L, k) ACC_LITS /\ L <= Fm /\ Fm + zlen fmt + 1 <= L + k) ->
  Forall (fun '(B, n) => 0 < n -> acc asegs m B n /\ rng_class RT Σ B n)
    ((Fm, zlen fmt + 1) :: IcptSnA.str_bufs slots args) ->
  gvsnprintf gops fmt args = Some out -> IcptSnA.vsn_shapeA fmt args -> zlen out <= GzPrintf.SN_TEXT_MAX ->
  VPI 0 Σ Σc c s st m mm lo sp tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
  g_size g1 <> 0 -> gz_skp g1 = 0 ->
  rt_credit RT Σ - CP + (gz_PhiN C KC phi g1 + KC + (C + KC) * zlen out) <= rt_credit RT Σc ->
  Z.of_nat (length (rt_live RT Σc)) <= LIVE_MAX ->
  (length (rt_live RT Σc) <= length (rt_live RT Σ) + lv_of FGzvprintf)%nat ->
  frm0 fc ->
  ASTA RT Σc (pin PMc mo0)
    (eq (MS (mkR rr (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 (wz (addr (g_self g0) + 120)) (wz (addr (g_self g0)))
                 a0 a1 a2 a3 a4 a5 a6 a7 (wz VA) (wz Fm) x4 (wz (addr (g_self g0) + 40)) x6 x7
                 (wz ((addr (g_self g0) + 120) ≫ 3 + SHB)) (wz SHB) (wz ((addr (g_self g0) + 40) ≫ 3 + SHB)) x11
                 t3 t4 t5 t6)
            F (wz VP_V) fc None mm (seg_rom asegs))) cf ->
  implMA asegs node nstep obsF (vp_mid g1 fmt args) st
    (vp_Q CP Σ c s m lo (Some g0) (addr (g_self g0)) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf.
Proof.
  intros CP Σ Σc c s st m mm lo g0 g1 fmt args slots out Fm VA PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
         s11 rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x4 x6 x7 x11 t3 t4 t5 t6 F fc
         Hfdo Hms Henv HART Hcall Hlo Hsp Hceil Hfk Hcr Hroom Hfmt Hva Hpl Hlit HBs Hgv Hsh Hol HW Hsz Hskp CR LVM LV
         Hfc HA.
  pose proof HW as ((Henv1 & Htp & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hgzf1 & ART1 & MI1 & STK1 & (j0 & j1 & j2 & FR1)
                    & FRS1 & SP1 & VS1 & LK1 & Hapi1 & Emd1 & Hmw0 & Efd1 & Hu1 & Hx1 & Hwr1 & Hszk1 & Hec1).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Henv as (Henv0 & _).
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  assert (HTPl : TP_A < lo) by (unfold TP_A, SEGTOP_A, STACK_WIN in *; lia).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo128 : lo + 128 <= bv_unsigned sp) by (clear - Hlo Hstk_rt; lia).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -128)) = bv_unsigned sp + -128) by (apply unsigned_lit; lia).
  assert (E16 : (bv_unsigned sp + -128) mod 16 = 0).
  { replace (bv_unsigned sp + -128) with (bv_unsigned sp + (-8) * 16) by lia. rewrite Z.mod_add by lia. exact Hsp. }
  assert (LOWc : rt_sp0 RT Σc - STACK_WIN <= lo) by (rewrite SP1; exact Hsp0).
  assert (Hmw1 : g_mode g1 = GZ_WRITE) by (rewrite Emd1; exact Hmw0).
  destruct (Hapi1 g1 eq_refl) as (Hsrc1 & Hwa1 & _).
  destruct (Hwa1 Hmw1) as (Hfresh1 & Hroom1 & Hsin1 & Hmsg1 & Hout1 & Hflat1 & Hszw1).
  pose proof Hgzf1 as Hgc. destruct Hgc as [[Hfile Hrel] Hok]. cbn in Hfile.
  destruct (Hok g1 eq_refl) as [Hgok [Hnz Hhi]].
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  assert (OLn : 0 <= (C + KC) * zlen out) by (apply Z.mul_nonneg_nonneg; [clear - HC HKC; lia| unfold zlen; lia]).
  assert (Ecn : cr_compN C KC phi g1 <= gz_PhiN C KC phi g1 + KC).
  { pose proof (gz_ind_range g1) as P2. unfold cr_compN. clear - P2 HKC. nia. }
  assert (CRe : rt_credit RT Σ - CP + (gz_PhiN C KC phi g1 + (C + KC) * zlen out) <= rt_credit RT Σc)
    by (clear - CR HKC; lia).
  remember (addr (g_self g0)) as A eqn:EA.
  assert (INA : In (A, 248) (rt_live RT Σc)).
  { rewrite Forall_forall in Hlive1. pose proof (Hlive1 _ (or_introl eq_refl)) as Xl. cbn [fst snd] in Xl.
    rewrite <- Hfile in Xl. exact Xl. }
  pose proof (af_live_range RT AF Σc mm _ _ ART1 INA) as (HAp0 & HAe & HAseg).
  pose proof (af_sp0_range RT AF Σc mm ART1) as SP0Rc.
  pose proof (af_sp0_win RT AF Σc mm ART1) as SPWc.
  assert (Hlo7 : 0x7fff7f800000 <= lo) by (clear - LOWc SPWc; unfold STACK_WIN in *; lia).
  pose proof (Halign _ _ _ _ _ _ _ Henv1) as HAL. inversion HAL as [|iv0 l0 HA8 _]. cbn [fst] in HA8.
  rewrite <- Hfile in HA8.
  assert (HAlo : A + 248 <= lo) by (clear - HAe LOWc; lia).
  assert (HAh : A + 248 < 2 ^ 47) by (clear - HAe SP0Rc; unfold USTACK_TOP, STACK_WIN in *; lia).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfld & Hmem & Hz & Hdisj & Hrng).
  unfold GZ_OFF_STRM in Hzs.
  pose proof Hfld as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9).
  destruct (Q1 Hsz) as (qin & Epin & Einp).
  assert (Hdl : zlen (b_data (g_in g1)) = 2 * g_size g1) by (rewrite (Hinlen Hsz), Hmw1; reflexivity).
  assert (Hinr : 0 < inp /\ inp + 2 * g_size g1 < 2 ^ 63).
  { pose proof Hrng as R. unfold gz_fp, gz_allocs, fp_of in R. rewrite (zf_owned_split _ _ g1 qin Hsz Epin) in R.
    cbn [map fst snd] in R. apply Forall_inv_tail in R. apply Forall_inv in R. cbn [fst snd] in R.
    rewrite <- Einp, Hdl in R. lia. }
  destruct Hsin1 as [off Eoff].
  assert (Eio : in_off g1 = off) by (unfold in_off; rewrite Eoff; reflexivity).
  pose proof (proj1 (Q9 Hmw1) Hsz) as N9. rewrite Eoff in N9.
  unfold vp_mid, gz_vacate. rewrite !gbind_mbind. rewrite Eio.
  destruct (Z.leb_spec (off + s_ain (g_strm g1)) (g_size g1)) as [Hle|Hgt]; cbv iota.
  - (* nothing to vacate *)
    rewrite gret_mret. apply (implMA_mret_bind nstep obsF). cbv beta iota.
    apply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _
             (fun ms => exists (m1 : mem) (b0 b1 b2 b3 b11 : word),
                ms = MS (mkR rr (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 (wz (A + 120)) (wz A) b0 b1 b2 b3 a4
                             (wz (A + 144)) (wz ((A + 136) ≫ 3 + SHB)) a7 (wz VA) (wz Fm) (wz 1) (wz (A + 40))
                             (wz (A + 136)) (wz (A + 48)) (wz ((A + 120) ≫ 3 + SHB)) (wz SHB)
                             (wz ((A + 40) ≫ 3 + SHB)) b11 t3 t4 t5 t6)
                        F (wz VP_E) fc None m1 (seg_rom asegs)
                /\ VPI 0 Σ Σc c s st m m1 lo sp tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
             cf Hms HA).
    { intros ms <-. destruct N9 as [[Eni Hoff]|(Eni & Eoff0 & Eain0)].
      - eapply (evt_mono asegs);
          [ eapply (vp_w6n RT AF A) with (seek := g_seek g1) (lo := lo) (ni := ni) (ai := s_ain (g_strm g1));
              first [exact HAp0 | exact HA8 | exact HAh | exact ART1 | exact LOWc | exact INA | exact FR1 | exact Hhead
                    | exact Hzs | exact MI1 | exact Htop | exact Hlo7 | exact HAlo
                    | (clear - Hlo128; lia) | (clear - Eni Hoff Hinr Hdl; lia) | (clear - Hain; lia)
                    | (clear - Hsize; lia) | (clear - Hinr Hsize; lia) | (clear - Eni Hle; lia)]
          | intros ms' (m1 & b0 & b1 & b2 & b3 & b11 & -> & FRn & GHn & ZSn & MUn & WMn & MIn);
            exists m1, b0, b1, b2, b3, b11; split; [reflexivity|];
            exact (vp_spill 0 Σ Σc c s st m mm m1 lo sp tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ Henv0 HW
                     Hlo128 Htop HTPl LOWc MUn WMn MIn
                     (vp_frame1_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FRn)) ].
      - rewrite Eni in Hzs.
        eapply (evt_mono asegs);
          [ eapply (vp_w6z RT AF A) with (seek := g_seek g1);
              first [exact HAp0 | exact HA8 | exact HAh | exact ART1 | exact INA | exact Hhead | exact Hzs | exact MI1]
          | intros ms' (b0 & ->); exists mm, b0, a1, a2, a3, x11; split; [reflexivity| exact HW] ]. }
    intros c2 HA2x.
    destruct (ASTA_unpack RT Σc _ _ c2 HA2x) as (ms2 & (m1 & b0 & b1 & b2 & b3 & b11 & -> & HW1) & HA2). clear HA2x.
    subst A.
    exact (vp_from_e CP Σ Σc c s st m m1 lo g0 g1 fmt args slots out Fm VA PMc mo0 c2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7
             s8 s9 s10 s11 rr t0 t1 t2 b0 b1 b2 b3 a4 a7 b11 t3 t4 t5 t6 F fc Hfdo Hms Henv HART Hcall Hlo Hsp Hceil Hfk
             Hcr Hroom Hfmt Hva Hpl Hlit HBs Hgv Hsh Hol HW1 Hsz Hskp CRe LVM LV Hfc HA2).
  - (* the pending input reaches into the second half: gz_comp(state, Z_NO_FLUSH), then next_in = in *)
    destruct N9 as [[Eni Hoff]|(Eni & Eoff0 & Eain0)]; [| exfalso; clear - Hgt Eoff0 Eain0 Hsize; lia].
    assert (Hain0 : s_ain (g_strm g1) = 0).
    { destruct (Z.eq_dec (s_ain (g_strm g1)) 0) as [E|E]; [exact E|]. exfalso.
      pose proof (Hroom1 Hsz E) as R. rewrite Eio in R. clear - R Hgt. lia. }
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf Hms HA).
    { intros ms <-.
      eapply (vp_w6c RT AF A) with (seek := g_seek g1) (lo := lo) (ni := ni) (ai := s_ain (g_strm g1));
        first [exact HAp0 | exact HA8 | exact HAh | exact ART1 | exact LOWc | exact INA | exact FR1 | exact Hhead
              | exact Hzs | exact MI1 | exact Htop | exact Hlo7 | exact HAlo
              | (clear - Hlo128; lia) | (clear - Eni Hoff Hinr Hdl; lia) | (clear - Hain; lia)
              | (clear - Hsize; lia) | (clear - Hinr Hsize; lia) | (clear - Eni Hgt; lia)]. }
    intros c2 HA2x.
    destruct (ASTA_unpack RT Σc _ _ c2 HA2x) as (ms2 & (m1 & b2 & b3 & -> & FRSa & GHa & ZSa & MUa & WMa & MIa) & HA2).
    clear HA2x.
    pose proof (vp_spill 0 Σ Σc c s st m mm m1 lo sp tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ Henv0 HW
                  Hlo128 Htop HTPl LOWc MUa WMa MIa (vp_frameS_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FRSa)) as HW1.
    pose proof HW1 as ((Henv1' & _ & _ & _ & _ & _) & Hfr1' & Hgzf1' & ART1' & MI1' & STK1' & _ & _ & _ & _ & _ & _
                       & _ & _ & _ & _ & _ & _ & _ & Hec1').
    rewrite <- EA in Hgzf1'.
    pose proof (HCOMP2 g1 A Z_NO_FLUSH 0) as HCo. rewrite Hpcc in HCo.
    rewrite vp_mbind_assoc.
    eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
    + apply HCo; [unfold Z_BLOCK, Z_NO_FLUSH; lia | exact Hmw1 | exact Hfresh1 | exact Hmsg1 | exact Hout1
                 | (clear - Hain0; lia) | exact Hsz].
    + exact (conj Henv1' (conj Htp (conj Hlive1 (conj Hcl1 (conj Hcf1 Hbd1))))).
    + split; [split; [exact Hgzf1'| reflexivity]|]. split; [rewrite gzw_wz; reflexivity|].
      split; [exact Hwr1|].
      split; [| split; [| exact Hec1']].
      * intros bs off' ua Eu Ha. rewrite Eoff in Eu. discriminate.
      * intros bs off' Eu Ha. rewrite Eoff in Eu. discriminate.
    + cbv beta. rewrite Eoff. constructor.
    + rewrite Esp. clear - Hlo Hstk_c. lia.
    + rewrite Esp. exact E16.
    + exact Hfc.
    + exact (pin_fdfs_only PMc mo0 Hfdo).
    + exact (pin_mat_stable PMc mo0 Hms).
    + exact ART1'.
    + split; [rewrite Esp; exact STK1'|]. split; [exact LOWc|].
      split; [rewrite Esp; unfold RT_STACK; clear - Hlo Hstk_rt; lia|]. split; [rewrite Esp; clear - Htop; lia|].
      rewrite Esp. exact E16.
    + rewrite Esp, (rt_ceil_vsh RT Σ Σc VS1). clear - Hceil. lia.
    + rewrite FRS1. clear - Hfk Hfkc. lia.
    + clear - CR Hcr OLn Ecn. lia.
    + change (Z.of_nat 0) with 0. clear - LVM. lia.
    + exact HA2.
    + intros [g2 r2] st2 cf2 (Σ2 & HAs2 & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2).
      cbv beta in CR2. cbn [fst] in CR2.
      destruct (asta_eq RT Σ2 _ _ cf2 HAs2) as (ms3 & (Hpost & Haft) & HC3).
      destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                         -> & Hfc2 & (Henv2 & _ & Hlive2 & Hcl2 & Hcf2 & Hbd2) & Hfr2 & Hkp2 & HR2).
      destruct Haft as (ART2 & MI2 & STK2). rewrite Esp in STK2. cbn [ms_mem] in ART2, MI2, STK2.
      destruct HR2 as (((He0 & Hf2) & Hfresh2 & Hmsg2 & Hout2) & Hwb2 & Hused2 & _ & Hsz2 & Hxp2 & _ & Hdir2 & _ & Hs02
                       & Hec2).
      cbn [fst snd] in Hf2, Hfresh2, Hmsg2, Hout2, Hwb2, Hused2, Hsz2, Hxp2, Hdir2, Hs02, Henv2, Hlive2, Hbd2, LK2.
      replace (ret_pc (wz VP_RC)) with (wz VP_RC) in HC3 by (symmetry; apply ret_pc_even; unfold VP_RC; lia).
      cbv beta iota.
      replace (s_ain (g_strm g2) =? 0) with true by (symmetry; apply Z.eqb_eq; exact Hs02).
      cbv iota. rewrite gret_mret. apply (implMA_mret_bind nstep obsF). cbv beta iota.
      destruct Hwb2 as (Emd2 & Efd2 & Hsr2 & Hsi2 & Hsw2).
      assert (Hmw2 : g_mode g2 = GZ_WRITE) by (rewrite Emd2; exact Hmw1).
      pose proof (Hsz2 Hsz) as Esz2.
      assert (Hsz2n : g_size g2 <> 0) by (rewrite Esz2; exact Hsz).
      destruct (Hsr2 Hsrc1 Hroom1) as [Hsrc2 Hroom2].
      assert (Hapi2 : api_ok (Some g2)).
      { apply api_of_wA; [exact Hmw2| exact Hfresh2| exact Hmsg2| exact Hout2| exact Hsrc2| exact Hroom2
                         | intros Hn; exfalso; exact (Hn Hs02)| exact (Hsi2 (ex_intro _ off Eoff))| exact (Hsw2 Hszw1)]. }
      (* gzvprintf's frame kept by gz_comp; the client framed from the entry *)
      assert (FRS2' : rw_cells asegs m2 (bv_unsigned sp + -128)
                        (vp_frameS (wz ((A + 136) ≫ 3 + SHB)) (wz (A + 144)) (wz ((A + 120) ≫ 3 + SHB))
                                   s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
      { apply (rw_cells_agree_nw asegs m1 m2 _ _ FRSa). intros y Hy. eapply Labove; [exact Hfr2| rewrite Esp; lia|].
        unfold ERRNO_IV. cbn [outside]. split; [|exact I]. clear - Hy HTPl Hlo128. unfold TP_A in *. lia. }
      assert (Hfr12 : frame c s st2 m m2 sp ERRNO_IV).
      { exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1' (Lmono _ _ _ _ _ sp _ ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite Esp; lia)
                                               (fun y Hy => Hy))). }
      assert (HW2 : VPI 0 Σ Σ2 c s st2 m m2 lo sp tp g0 g2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
      { unfold VPI, VPG. rewrite <- EA.
        split; [exact (conj Henv2 (conj Htp (conj Hlive2 (conj Hcl2 (conj Hcf2 Hbd2)))))|].
        split; [exact Hfr12|]. split; [exact Hf2|]. split; [exact ART2|]. split; [exact MI2|]. split; [exact STK2|].
        split; [do 3 eexists; exact (vp_frameS_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FRS2')|].
        split; [rewrite FRS2; exact FRS1|]. split; [rewrite SP2; exact SP1|]. split; [rewrite VS2; exact VS1|].
        split; [exact (live_keep_trans _ _ _ _ _ _ _ LK1 LK2)|].
        split; [exact Hapi2|]. split; [rewrite Emd2; exact Emd1|]. split; [exact Hmw0|].
        split; [rewrite Efd2; exact Efd1|]. split; [rewrite Hused2; exact Hu1|]. split; [rewrite Hxp2; exact Hx1|].
        split; [rewrite Efd2; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr2 Hwr1)|].
        split; [| exact Hec2].
        apply (sz_keep_trans _ _ _ Hszk1).
        apply sz_keep_of; [exact Emd2| intros _; exact Esz2| intros E; exfalso; exact (Hsz E)| rewrite Hxp2; lia]. }
      (* gz_comp's handle at the state block; the walk: next_in = in *)
      pose proof Hf2 as Hf2c. destruct Hf2c as [[Hfile2 Hrel2] Hok2]. cbn in Hfile2.
      destruct (Hok2 g2 eq_refl) as [Hgok2 _].
      destruct Hrel2 as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2 & ao2
                         & pad02 & pad12 & p12 & p22 & Hhead2 & Hzs2 & Hfld2 & Hmem2 & Hz2 & Hdisj2 & Hrng2).
      unfold GZ_OFF_STRM in Hzs2. rewrite Hs02 in Hzs2.
      pose proof Hfld2 as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
      destruct (G1 Hsz2n) as (qin2 & Epin2 & Einp2).
      assert (INA2 : In (A, 248) (rt_live RT Σ2)).
      { rewrite Forall_forall in Hlive2. pose proof (Hlive2 _ (or_introl eq_refl)) as Xl. cbn [fst snd] in Xl.
        rewrite <- Hfile2 in Xl. exact Xl. }
      assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOWc).
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true
                (asta_pin RT Σ2 _ _ cf2 HC3)).
      { intros ms <-.
        eapply (vp_w7 RT AF A) with (seek := g_seek g2) (lo := lo);
          first [exact HAp0 | exact HA8 | exact HAh | exact ART2 | exact LOW2 | exact INA2 | exact FRS2' | exact Hhead2
                | exact Hzs2 | exact MI2 | exact Htop | exact Hlo7 | exact HAlo | (clear - Hlo128; lia)]. }
      intros c4 HA4x.
      destruct (ASTA_unpack RT Σ2 _ _ c4 HA4x)
        as (ms4 & (m3 & b0 & b1 & b2' & -> & FR3 & GH3 & ZS3 & MU3 & WM3 & MI3) & HA4).
      clear HA4x.
      set (gv := set_src (SrcIn 0) g2) in *.
      assert (ART3 : ART RT Σ2 m3).
      { apply (ART_of_munch RT AF Σ2 m2 m3 _ lo ART2 LOW2 MU3 WM3).
        apply wclient_cons; [| apply wclient_nil]. intros y Hy. right; right; left. exists A, 248.
        split; [exact INA2| clear - Hy; lia]. }
      assert (Hsep_in2 : A + 248 <= inp2 \/ inp2 + zlen (b_data (g_in g2)) <= A).
      { pose proof Hdisj2 as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (zf_owned_split _ _ g2 qin2 Hsz2n Epin2) in D.
        cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
        rewrite <- Hfile2, <- Einp2 in D1. unfold GZ_STATE_SIZE in D1. lia. }
      assert (Hrel3 : GzRel.gz_rel asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m3 (addr (g_self g2)) gv).
      { eapply (gz_rel_zin asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri
                 m2 m3 g2 gv nxt2 inp2 outp2 start2 skip2 ni2 inp2 no2 ti2 to2 how2 eof2 past2 rst2 ao2 pad02 pad12 p12 p22
                 nxt2 start2 skip2 no2 how2 eof2 past2 rst2 ao2).
        - exact Hsz2n.
        - exact Hfld2.
        - exact Hmem2.
        - rewrite <- Hfile2. exact Hz2.
        - exact Hdisj2.
        - exact Hrng2.
        - eapply zf_hzin_keeps; [exact Hsz2n| exact Epin2| exact Hdisj2| | exact WM3].
          eapply munch_weaken; [| exact MU3]. intros y Hy. cbn [outside] in Hy |- *.
          rewrite <- Hfile2 in Hy. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hy. destruct Hy as (Hy1 & _).
          clear - Hy1. split; [lia| exact I].
        - rewrite <- Hfile2. exact GH3.
        - rewrite <- Hfile2. unfold GZ_OFF_STRM. change (s_ain (g_strm gv)) with (s_ain (g_strm g2)). rewrite Hs02.
          exact ZS3.
        - refine (conj G1 (conj G2 (conj G3 (conj G4 (conj G5 (conj G6 (conj _ (conj G8
                    (gv_f9 gv inp2 eq_refl Hsz2n ltac:(unfold zlen; lia)))))))))).
          intros Hn. exfalso. apply Hn. exact Hs02.
        - pose proof Hmem2 as (Hinm2 & _). change (b_data (g_in gv)) with (b_data (g_in g2)).
          eapply u8arr_transport; [exact (Hinm2 Hsz2n)| exact MU3| exact WM3|].
          unfold gz_bytes. rewrite length_map. cbn [disjoint_from]. clear - Hsep_in2. unfold zlen in Hsep_in2.
          split; [lia| exact I].
        - intros Hn. exfalso. apply Hn. exact Hs02.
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
        - reflexivity. }
      assert (Hgzf3 : gzf st2 m3 A (Some gv)).
      { split; [split; [exact Hfile2| rewrite Hfile2; exact Hrel3]|].
        intros g' E. injection E as <-. split; [apply gv_ok_src; exact Hgok2| split; [exact Hnz| exact Hhi]]. }
      assert (Hin_b2 : In (A, A + 248) (fp_of addr (owned (Some g2)))).
      { change (owned (Some g2)) with ((g_self g2, GZ_STATE_SIZE) :: gz_owned dblocks iblocks g2).
        cbn [fp_of map fst snd]. left. rewrite <- Hfile2. reflexivity. }
      assert (MUo3 : munch ((lo, bv_unsigned sp) :: fp_of addr (owned (Some g2))) m2 m3).
      { eapply munch_weaken; [| exact MU3]. intros y Hy. cbn [outside] in Hy. destruct Hy as [_ Ho].
        pose proof (outside_mem _ _ _ _ Hin_b2 Ho) as O1. cbn [outside]. clear - O1. split; [lia| exact I]. }
      assert (Hapi3 : api_ok (Some gv)).
      { apply api_of_wA; [exact Hmw2| exact Hfresh2| exact Hmsg2| exact Hout2| intros _; exists 0; reflexivity
                         | intros _ Hn; exfalso; exact (Hn Hs02)| intros _; reflexivity| exists 0; reflexivity
                         | exact (Hsw2 Hszw1)]. }
      assert (HW3 : VPI 0 Σ Σ2 c s st2 m m3 lo sp tp g0 gv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
      { subst A.
        apply (vp_step (api_ok (Some g2)) (api_ok (Some gv)) 0 0 Σ Σ2 c s st2 m m2 m3 lo sp tp g0 g2 gv ra s0 s1 s2 s3 s4
                 s5 s6 s7 s8 s9 s10 s11 _ _ _ Henv0 HW2 Hlo128 Hsp63 HTPl MUo3 WM3 MI3 ART3
                 (vp_frameS_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR3) eq_refl Hgzf3 Hapi3 eq_refl eq_refl).
        - change (gz_used g2 <= gz_used g0 + 0). rewrite Hused2. exact Hu1.
        - change (x_pos (g_x g0) <= x_pos (g_x g2)). rewrite Hxp2. exact Hx1.
        - apply (sz_keep_trans _ _ _ Hszk1).
          apply sz_keep_of; [exact Emd2| intros _; exact Esz2| intros E; exfalso; exact (Hsz E)|].
          change (x_pos (g_x g1) <= x_pos (g_x g2)). rewrite Hxp2. lia. }
      assert (Hskp3 : gz_skp gv = 0).
      { change (gz_skp g2 = 0). unfold gz_used in Hused2. unfold gz_skp in Hskp |- *. clear - Hused2 Hxp2 Hskp. lia. }
      assert (CR3 : rt_credit RT Σ - CP + (gz_PhiN C KC phi gv + (C + KC) * zlen out) <= rt_credit RT Σ2).
      { change (gz_PhiN C KC phi gv) with (cr_backN C KC phi g2). clear - CR CR2 Ecn. lia. }
      subst A.
      exact (vp_from_e CP Σ Σ2 c s st2 m m3 lo g0 gv fmt args slots out Fm VA (fun _ => True) (cfg_model cf2) c4 ra sp gp
               tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz VP_RC) v0 v1 v2 b0 b1 b2' e3 e4 e7
               (wz ((addr (g_self g0) + 48) ≫ 3 + SHB)) v3 v4 v5 v6 FF2 fc2 fdfs_only_true mat_stable_true Henv HART Hcall
               Hlo Hsp Hceil Hfk Hcr Hroom Hfmt Hva Hpl Hlit HBs Hgv Hsh Hol HW3 Hsz2n Hskp3 CR3
               ltac:(clear - LVM LV2; lia) ltac:(clear - LV LV2; lia) Hfc2 HA4).
Qed.

(** zlib 1.4: gz_init's ASan statement does not say that it leaves size = want ([size_want], which the API
    invariant holds); the model's run gives it. *)
Lemma vp_implMA_path : forall {X : Type} (act : @M St X) (s0 : St) (Q : X -> St -> config -> Prop) (cf : config),
  implMA asegs node nstep obsF act s0 Q cf ->
  implMA asegs node nstep obsF act s0
    (fun a s' c' => (exists mo tr mo1, tpath nstep (act s0) mo tr (Exc.Ok (a, s')) mo1) /\ Q a s' c') cf.
Proof.
  intros X act s0 Q cf H Hu. eapply cps_conseq; [exact (H Hu)| intros c0 E; exact E|].
  intros c' (a & s' & mo1 & Hp & Ho & HQ). exists a, s', mo1. split; [exact Hp|]. split; [exact Ho|].
  split; [exists (cfg_model cf), [], mo1; exact Hp| exact HQ].
Qed.

Lemma vp_tpath_gbind_inv : forall {X Y : Type} (c : @M St X) (k : X -> @M St Y) (s0 : St) mo tr (r : Y * St) mo',
  tpath nstep (gbind gops c k s0) mo tr (Exc.Ok r) mo' ->
  exists tr1 (a : X) (s1 : St) mo1 tr2,
    tpath nstep (c s0) mo tr1 (Exc.Ok (a, s1)) mo1 /\ tpath nstep (k a s1) mo1 tr2 (Exc.Ok r) mo'.
Proof.
  intros X Y c k s0 mo tr r mo' H. rewrite gbind_mbind in H. unfold mbind in H.
  apply ITree.tpath_ebind in H. destruct H as [[_ E]|(tr1 & [a s1] & mo1 & tr2 & H1 & H2 & _)]; [discriminate E|].
  exists tr1, a, s1, mo1, tr2. split; [exact H1| exact H2].
Qed.

Lemma vp_tpath_gret_inv : forall {X : Type} (a : X) (s0 : St) mo tr (r : X * St) mo',
  tpath nstep (gret gops a s0) mo tr (Exc.Ok r) mo' -> r = (a, s0).
Proof.
  intros X a s0 mo tr r mo' H. rewrite gret_mret in H. unfold mret in H. cbn [tpath] in H.
  destruct H as (E & _ & _). injection E as E. symmetry. exact E.
Qed.

Lemma vp_init_want : forall (g : G) (s0 : St) mo tr (g' : G) (z : Z) (s' : St) mo1,
  tpath nstep (gz_init gops g s0) mo tr (Exc.Ok ((g', z), s')) mo1 -> z = 0 -> size_want g'.
Proof.
  intros g s0 mo tr g' z s' mo1 H Hz. unfold gz_init in H.
  destruct (g_direct g =? 0) eqn:Ed.
  all: repeat (cbn [set_in g_direct] in H; rewrite ?Ed in H; cbn [set_in g_direct] in H;
               apply vp_tpath_gbind_inv in H;
               let xx := fresh "xx" in destruct H as (? & xx & ? & ? & ? & _ & H);
               lazymatch type of xx with option _ => destruct xx | sum _ _ => destruct xx | _ => idtac end).
  all: cbn [set_in g_direct] in H; rewrite ?Ed in H; cbn [set_in g_direct] in H.
  all: try (apply vp_tpath_gret_inv in H; injection H as E1 E2 _; subst;
            first [ discriminate | lia | (unfold size_want; right; reflexivity) ]).
Qed.

(** gz_error keeps the fields' C ranges (GzAW/PGzflushA's [fl_gz_ok_err], whose proof this is). *)
Lemma vp_gz_ok_err : forall (g g' : G) err, gz_ok g -> err_result g err g' -> in_int err -> gz_ok g'.
Proof.
  intros g g' err Hok (h' & e' & mg' & -> & He & Hh) Herr.
  pose proof Hok as (Hhave & Hnext & Hpos & Hmd & Hfd & Hsz & Hwnt & Hdir & Hhw & Hst & Heo & Hpa & Hlv & Hstr &
                     Hrs & Hsk & Hsk2 & Her2 & Hai & Hno & Hao & Hil & Hol & Hpt & Hpl & ?Hag).
  unfold gz_ok, out_live in *.
  cbn [set_msg set_err set_have set_x g_self g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_how g_again
       g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm x_have x_next x_pos].
  unfold in_int in *.
  destruct He as [He|He]; destruct Hh as [Hh|Hh]; subst e' h'; unfold Z_MEM_ERROR in *;
    repeat split; try lia; try assumption.
Qed.

(** The invariant at the first point inside the frame: after the prologue's stores, at the entry's runtime, state
    and handle. *)
Lemma vp_enter : forall (Σ : rts RT) (c : Cl) (s : St) (m m1 : mem) (lo : Z) (sp tp : word) (g : G)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j0 j1 j2 : list byte),
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g)) sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo + 128 <= bv_unsigned sp ->
  gzf s m (addr (g_self g)) (Some g) -> api_ok (Some g) -> g_mode g = GZ_WRITE -> wr_ok s (g_fd g) -> errno_cellA m ->
  munch [(bv_unsigned sp - 128, bv_unsigned sp)] m m1 -> wmono asegs m m1 -> mem_inv asegs m1 ->
  rw_cells asegs m1 (bv_unsigned sp + -128) (vp_frame j0 j1 j2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  VPI 0 Σ Σ c s s m m1 lo sp tp g g ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.
Proof.
  intros Σ c s m m1 lo sp tp g ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j1 j2
         Henv HART Hcall Hlo128 Hf Hapi Hmw Hwok Hec MU1 WM1 MI1 FR1.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof Hst as (Hlo0 & _ & _).
  pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  assert (HTPl : TP_A < lo) by (unfold TP_A, SEGTOP_A, STACK_WIN in *; lia).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -128)) = bv_unsigned sp + -128) by (apply unsigned_lit; lia).
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 _ lo HART Hsp0 MU1 WM1).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP in *. lia. }
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hssep.
  assert (Hk0 : keeps asegs (fp_of addr (owned (Some g))) m m1).
  { apply (disj_all_keeps asegs _ _ m m1 MU1 WM1). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr (owned (Some g))) m m1).
  { eapply munch_weaken; [| exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  pose proof (Lpush c s m m1 (owned (Some g)) sp (wz (bv_unsigned sp + -128)) tp lo Henv0 ltac:(rewrite Esp; lia) MUo
                WM1 MI1) as Henv1.
  destruct (Lown c s m m1 (owned (Some g)) sp tp lo Henv0 MUo WM1 MI1) as [_ Hfr0].
  pose proof (Lstk _ _ _ _ _ _ _ Henv1) as STK1. rewrite Esp in STK1.
  destruct (Hapi g eq_refl) as (Hsrc & _).
  unfold VPI, VPG.
  split; [exact (conj Henv1 (conj Htp (conj Hlive (conj Hcl (conj Hcf Hbd)))))|].
  split; [exact (Lmono c s s m m1 sp sp [] ERRNO_IV Hfr0 (Z.le_refl _) (fun _ _ => I))|].
  split; [exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m1 _ g Hf Hsrc Hk0)|].
  split; [exact ART1|]. split; [exact MI1|]. split; [exact STK1|]. split; [exists j0, j1, j2; exact FR1|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact (live_keep_refl _ _ _)|].
  split; [exact Hapi|]. split; [reflexivity|]. split; [exact Hmw|]. split; [reflexivity|].
  split; [lia|]. split; [lia|]. split; [exact Hwok|].
  split; [exact (sz_keep_refl (Some g))|].
  apply (errno_munch m m1 _ Hec MU1 WM1). cbn [disjoint_from]. split; [| exact I]. unfold TP_A in *. lia.
Qed.

(** The invariant after a callee's return (its post's env, frame and runtime facts), at the handle [g2] it leaves;
    [X] is the callee's client footprint ([] or ERRNO_IV). *)
Lemma vp_callback : forall (P : Prop) (U U' : Z) (X : list (Z * Z)) (Σ Σc Σ2 : rts RT) (c : Cl) (s st st2 : St)
    (m mm m2 : mem) (lo : Z) (sp tp : word) (g0 g1 g2 : G) (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word),
  VPG P U Σ Σc c s st m mm lo sp tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
  lo + 128 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 -> TP_A < lo ->
  (forall y, outside ERRNO_IV y -> outside X y) -> (forall y, TP_A < y -> outside X y) ->
  env c st2 m2 (owned (Some g2)) (wz (bv_unsigned sp + -128)) tp lo ->
  Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ2)) (owned (Some g2)) ->
  incl (cl_live c) (rt_live RT Σ2) -> incl (cl_frames c) (rt_frames RT Σ2) ->
  (length (rt_live RT Σ2) <= length (cl_live c) + length (owned (Some g2)))%nat ->
  frame c st st2 mm m2 (wz (bv_unsigned sp + -128)) X ->
  ART RT Σ2 m2 -> mem_inv asegs m2 -> stk asegs m2 lo (bv_unsigned sp + -128) ->
  rt_frames RT Σ2 = rt_frames RT Σc -> rt_sp0 RT Σ2 = rt_sp0 RT Σc -> rt_vsh RT Σ2 = rt_vsh RT Σc ->
  live_keep addr (rt_live RT Σc) (rt_live RT Σ2) (owned (Some g1)) (owned (Some g2)) ->
  gzf st2 m2 (addr (g_self g0)) (Some g2) -> api_ok (Some g2) ->
  g_mode g2 = g_mode g1 -> g_fd g2 = g_fd g1 ->
  gz_used g2 <= gz_used g0 + U' -> x_pos (g_x g0) <= x_pos (g_x g2) -> sz_keep (Some g1) (Some g2) ->
  errno_cellA m2 ->
  VPI U' Σ Σ2 c s st2 m m2 lo sp tp g0 g2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.
Proof.
  intros P U U' X Σ Σc Σ2 c s st st2 m mm m2 lo sp tp g0 g1 g2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         HW Hlo128 Hsp63 HTP HX1 HX2 Henv2 Hlive2 Hcl2 Hcf2 Hbd2 Hfr2 ART2 MI2 STK2 FRS2 SP2 VS2 LK2 Hgzf2 Hapi2 Emd2
         Efd2 Hu2 Hx2 Hszk2 Hec2.
  destruct HW as ((Henv1 & Htp & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hgzf1 & ART1 & MI1 & STK1 & (j0 & j1 & j2 & FR1)
                  & FRS1 & SP1 & VS1 & LK1 & _ & Emd1 & Hmw0 & Efd1 & Hu1 & Hx1 & Hwr1 & Hszk1 & Hec1).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof STK1 as (Hlo0 & _ & _).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -128)) = bv_unsigned sp + -128) by (apply unsigned_lit; lia).
  unfold VPI, VPG.
  split; [exact (conj Henv2 (conj Htp (conj Hlive2 (conj Hcl2 (conj Hcf2 Hbd2)))))|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono _ _ _ _ _ sp _ X ERRNO_IV Hfr2 ltac:(rewrite Esp; lia) HX1))|].
  split; [exact Hgzf2|]. split; [exact ART2|]. split; [exact MI2|]. split; [exact STK2|].
  split.
  { exists j0, j1, j2. apply (rw_cells_agree_nw asegs mm m2 _ _ FR1). intros y Hy.
    eapply Labove; [exact Hfr2| rewrite Esp; lia|]. apply HX2. lia. }
  split; [rewrite FRS2; exact FRS1|]. split; [rewrite SP2; exact SP1|]. split; [rewrite VS2; exact VS1|].
  split; [exact (live_keep_trans _ _ _ _ _ _ _ LK1 LK2)|].
  split; [exact Hapi2|]. split; [rewrite Emd2; exact Emd1|]. split; [exact Hmw0|]. split; [rewrite Efd2; exact Efd1|].
  split; [exact Hu2|]. split; [exact Hx2|].
  split; [rewrite Efd2; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr2 Hwr1)|].
  split; [exact (sz_keep_trans _ _ _ Hszk1 Hszk2)| exact Hec2].
Qed.

(** ERRNO_IV lies below any address above the thread pointer. *)
Lemma vp_out_errno : forall x, TP_A < x -> outside ERRNO_IV x.
Proof. intros x Hx. unfold ERRNO_IV. cbn [outside]. split; [lia| exact I]. Qed.

(** gz_error, gz_init and gz_zero by their contracts (GzLibContractsA, GzWriteContractsA): their entries, their
    stacks, fake frames and live chunks within gzvprintf's. *)
Hypothesis Hpce : pc_of FGz_error = VP_ERR.
Hypothesis Hpci : pc_of FGz_init = VP_INIT.
Hypothesis Hpcz : pc_of FGz_zero = VP_ZERO.
Hypothesis Hstk_e : 128 + stack_of FGz_error <= stack_of FGzvprintf.
Hypothesis Hstk_i : 128 + stack_of FGz_init <= stack_of FGzvprintf.
Hypothesis Hstk_z : 128 + stack_of FGz_zero <= stack_of FGzvprintf.
Hypothesis Hfks : (fk_of FGz_error <= fk_of FGzvprintf)%nat /\ (fk_of FGz_init <= fk_of FGzvprintf)%nat
                  /\ (fk_of FGz_zero <= fk_of FGzvprintf)%nat.
Hypothesis Hlvs : (lv_of FGz_error + lv_of FGz_init <= lv_of FGzvprintf)%nat.
Hypotheses (HPHI0 : 0 <= PHI0) (Hcri : 0 <= cr_of FGz_init) (Hcre : 0 <= cr_of FGz_error).
Hypothesis HERR : gz_error_stmtA gops pc_of stack_of addr env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Hypothesis Hdblen : forall d, (length (dblocks d) <= 6)%nat.
Hypothesis Hiblen : forall i, (length (iblocks i) <= 6)%nat.
Hypothesis HINIT : gz_init_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
                     cl_live cl_frames RT nstep fk_of cr_of lv_of phi PHI0.
Hypothesis HZERO2 : gz_zero_stmt2A gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                      env frame cl_live cl_frames wr_ok RT nstep fk_of C KC phi.

(** The model from the skip test on. *)
Definition vp_skp (g : G) (fmt : list Z) (args : list gz_arg) : M St (option G * Z) :=
  gbind gops (gz_seek_pending gops gfuel g) (fun y => let '(g1, r1) := y in
    if r1 =? -1 then gret gops (Some g1, g_err g1) else vp_mid g1 fmt args).

(** From the skip test [VP_S] (the buffers allocated): no skip pending, or gz_zero(state) by [HZERO2] (it cannot
    fail once the buffers exist); then [vp_from_v].  The credit is the handle's potential (the seek's zeros in it),
    gz_comp's [KC] and the text's. *)
Lemma vp_from_s : forall (CP : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm : mem) (lo : Z) (g0 g : G)
    (fmt : list Z) (args : list gz_arg) (slots : list word) (out : list Z) (Fm VA : Z)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x4 x6 x7 x11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  fdfs_only PMc -> mat_stable PMc ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g0)) sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo <= bv_unsigned sp - stack_of FGzvprintf -> bv_unsigned sp mod 16 = 0 ->
  bv_unsigned sp <= rt_ceil RT Σ -> (length (rt_frames RT Σ) + fk_of FGzvprintf <= FRAMES_MAX)%nat ->
  CP <= rt_credit RT Σ ->
  gz_room (Some g0) GzPrintf.SN_TEXT_MAX ->
  IcptSnA.fmt_inA asegs m Fm VA fmt -> GzPrintf.vargs asegs m (bv_unsigned sp) VA slots args ->
  IcptSnA.vsn_placeA Fm VA fmt slots args ->
  (IcptSnA.fmt_atA asegs Fm fmt -> exists L k, In (L, k) ACC_LITS /\ L <= Fm /\ Fm + zlen fmt + 1 <= L + k) ->
  Forall (fun '(B, n) => 0 < n -> acc asegs m B n /\ rng_class RT Σ B n)
    ((Fm, zlen fmt + 1) :: IcptSnA.str_bufs slots args) ->
  gvsnprintf gops fmt args = Some out -> IcptSnA.vsn_shapeA fmt args -> zlen out <= GzPrintf.SN_TEXT_MAX ->
  VPI 0 Σ Σc c s st m mm lo sp tp g0 g ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
  g_size g <> 0 ->
  rt_credit RT Σ - CP + (gz_Phi C KC phi g + KC + (C + KC) * zlen out) <= rt_credit RT Σc ->
  Z.of_nat (length (rt_live RT Σc)) <= LIVE_MAX ->
  (length (rt_live RT Σc) <= length (rt_live RT Σ) + lv_of FGzvprintf)%nat ->
  frm0 fc ->
  ASTA RT Σc (pin PMc mo0)
    (eq (MS (mkR rr (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 (wz (addr (g_self g0) + 120)) (wz (addr (g_self g0)))
                 a0 a1 a2 a3 a4 a5 a6 a7 (wz VA) (wz Fm) x4 (wz (addr (g_self g0) + 40)) x6 x7
                 (wz ((addr (g_self g0) + 120) ≫ 3 + SHB)) (wz SHB) (wz ((addr (g_self g0) + 40) ≫ 3 + SHB)) x11
                 t3 t4 t5 t6)
            F (wz VP_S) fc None mm (seg_rom asegs))) cf ->
  implMA asegs node nstep obsF (vp_skp g fmt args) st
    (vp_Q CP Σ c s m lo (Some g0) (addr (g_self g0)) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf.
Proof.
  intros CP Σ Σc c s st m mm lo g0 g fmt args slots out Fm VA PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
         s11 rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x4 x6 x7 x11 t3 t4 t5 t6 F fc
         Hfdo Hms Henv HART Hcall Hlo Hsp Hceil Hfk Hcr Hroom Hfmt Hva Hpl Hlit HBs Hgv Hsh Hol HW Hsz CR LVM LV
         Hfc HA.
  pose proof HW as ((Henv1 & Htp & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hgzf1 & ART1 & MI1 & STK1 & _
                    & FRS1 & SP1 & VS1 & LK1 & Hapi1 & Emd1 & Hmw0 & Efd1 & Hu1 & Hx1 & Hwr1 & Hszk1 & Hec1).
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  assert (HTPl : TP_A < lo) by (unfold TP_A, SEGTOP_A, STACK_WIN in *; lia).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo128 : lo + 128 <= bv_unsigned sp) by (clear - Hlo Hstk_rt; lia).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -128)) = bv_unsigned sp + -128) by (apply unsigned_lit; lia).
  assert (E16 : (bv_unsigned sp + -128) mod 16 = 0).
  { replace (bv_unsigned sp + -128) with (bv_unsigned sp + (-8) * 16) by lia. rewrite Z.mod_add by lia. exact Hsp. }
  assert (LOWc : rt_sp0 RT Σc - STACK_WIN <= lo) by (rewrite SP1; exact Hsp0).
  assert (Hmw : g_mode g = GZ_WRITE) by (rewrite Emd1; exact Hmw0).
  destruct (Hapi1 g eq_refl) as (Hsrc & Hwa & _).
  destruct (Hwa Hmw) as (Hfresh & Hroomg & Hsin & Hmsg & Hout & Hflat & Hszw).
  pose proof Hgzf1 as Hgc. destruct Hgc as [[Hfile Hrel] Hok]. cbn in Hfile.
  destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  assert (OLn : 0 <= (C + KC) * zlen out) by (apply Z.mul_nonneg_nonneg; [clear - HC HKC; lia| unfold zlen; lia]).
  remember (addr (g_self g0)) as A eqn:EA.
  assert (INA : In (A, 248) (rt_live RT Σc)).
  { rewrite Forall_forall in Hlive1. pose proof (Hlive1 _ (or_introl eq_refl)) as Xl. cbn [fst snd] in Xl.
    rewrite <- Hfile in Xl. exact Xl. }
  pose proof (af_live_range RT AF Σc mm _ _ ART1 INA) as (HAp0 & HAe & _).
  pose proof (af_sp0_range RT AF Σc mm ART1) as SP0Rc.
  pose proof (Halign _ _ _ _ _ _ _ Henv1) as HAL. inversion HAL as [|iv0 l0 HA8 _]. cbn [fst] in HA8.
  rewrite <- Hfile in HA8.
  assert (HAh : A + 248 < 2 ^ 47) by (clear - HAe SP0Rc; unfold USTACK_TOP, STACK_WIN in *; lia).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & _ & Hfld & _).
  pose proof Hfld as (_ & _ & _ & _ & _ & Q6 & _). subst skip.
  unfold vp_skp, gz_seek_pending.
  destruct (Z.eqb_spec (g_skip g) 0) as [Esk|Esk].
  - (* no skip pending *)
    change (negb true) with false. cbv iota. rewrite gbind_mbind, gret_mret. apply (implMA_mret_bind nstep obsF).
    cbv beta iota. change (0 =? -1) with false. cbv iota.
    assert (Hskp0 : gz_skp g = 0) by (unfold gz_skp; rewrite Esk; destruct (g_seek g =? 0); reflexivity).
    assert (CRv : rt_credit RT Σ - CP + (gz_PhiN C KC phi g + KC + (C + KC) * zlen out) <= rt_credit RT Σc).
    { assert (E : gz_Phi C KC phi g = gz_PhiN C KC phi g).
      { unfold gz_Phi, gz_pot, gz_pend, gz_PhiN. rewrite Hskp0. ring. }
      rewrite E in CR. exact CR. }
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf Hms HA).
    { intros ms <-. eapply (vp_w4n RT AF A) with (seek := g_seek g);
        first [exact HAp0 | exact HA8 | exact HAh | exact ART1 | exact INA | exact Hhead | exact Esk | exact MI1]. }
    intros c2 HA2x. destruct (ASTA_unpack RT Σc _ _ c2 HA2x) as (ms2 & (b0 & b1 & ->) & HA2). clear HA2x.
    subst A.
    exact (vp_from_v CP Σ Σc c s st m mm lo g0 g fmt args slots out Fm VA PMc mo0 c2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7
             s8 s9 s10 s11 rr t0 t1 t2 b0 b1 a2 a3 a4 a5 a6 a7 x4 x6 x7 x11 t3 t4 t5 t6 F fc Hfdo Hms Henv HART Hcall Hlo
             Hsp Hceil Hfk Hcr Hroom Hfmt Hva Hpl Hlit HBs Hgv Hsh Hol HW Hsz Hskp0 CRv LVM LV Hfc HA2).
  - (* a skip pending: gz_zero(state) *)
    change (negb false) with true. cbv iota. rewrite gbind_mbind.
    assert (Eskp : gz_skp g = g_skip g).
    { unfold gz_skp. rewrite (gz_ok_seek g Hgok).
      destruct (Z.eqb_spec (g_skip g) 0) as [E|E]; [exfalso; exact (Esk E)| reflexivity]. }
    assert (Ecz : cr_zero C KC phi g = gz_Phi C KC phi g).
    { unfold cr_zero, gz_PhiN, gz_Phi, gz_pot, gz_pend. rewrite Eskp. ring. }
    assert (Hrm : x_pos (g_x g) + g_skip g <= POS_MAX).
    { pose proof (Hroom g0 eq_refl) as Hr0. pose proof (gz_used_ok g Hgok) as Eu. rewrite Eu in Hu1.
      unfold gz_used in Hu1. unfold GzPrintf.SN_TEXT_MAX in Hr0. clear - Hu1 Hr0. lia. }
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf Hms HA).
    { intros ms <-. eapply (vp_w4z RT AF A) with (seek := g_seek g);
        first [exact HAp0 | exact HA8 | exact HAh | exact ART1 | exact INA | exact Hhead | exact Esk | exact Hskip
              | exact MI1]. }
    intros c2 HA2x. destruct (ASTA_unpack RT Σc _ _ c2 HA2x) as (ms2 & (b1 & ->) & HA2). clear HA2x.
    pose proof (HZERO2 g A ltac:(clear - Hskip Esk; lia) Hmw Hrm Hfresh Hmsg Hout Hsrc Hroomg Hsz) as HZ.
    rewrite Hpcz in HZ.
    destruct Hfks as (Hfke & Hfki & Hfkz).
    eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
    + exact HZ.
    + exact (conj Henv1 (conj Htp (conj Hlive1 (conj Hcl1 (conj Hcf1 Hbd1))))).
    + split; [split; [exact Hgzf1| reflexivity]|]. split; [exact Hwr1| exact Hec1].
    + constructor.
    + rewrite Esp. clear - Hlo Hstk_z. lia.
    + rewrite Esp. exact E16.
    + exact Hfc.
    + exact (pin_fdfs_only PMc mo0 Hfdo).
    + exact (pin_mat_stable PMc mo0 Hms).
    + exact ART1.
    + split; [rewrite Esp; exact STK1|]. split; [exact LOWc|].
      split; [rewrite Esp; unfold RT_STACK; clear - Hlo Hstk_rt; lia|]. split; [rewrite Esp; clear - Htop; lia|].
      rewrite Esp. exact E16.
    + rewrite Esp, (rt_ceil_vsh RT Σ Σc VS1). clear - Hceil. lia.
    + rewrite FRS1. clear - Hfk Hfkz. lia.
    + rewrite Ecz. clear - CR Hcr OLn HKC. lia.
    + change (Z.of_nat 0) with 0. clear - LVM. lia.
    + exact HA2.
    + intros [g1 r1] st2 cf2 (Σ2 & HAs2 & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2).
      cbv beta in CR2. cbn [fst] in CR2.
      destruct (asta_eq RT Σ2 _ _ cf2 HAs2) as (ms3 & (Hpost & Haft) & HC3).
      destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                         -> & Hfc2 & (Henv2 & _ & Hlive2 & Hcl2 & Hcf2 & Hbd2) & Hfr2 & Hkp2 & HR2).
      destruct Haft as (ART2 & MI2 & STK2). rewrite Esp in STK2. cbn [ms_mem] in ART2, MI2, STK2.
      destruct HR2 as (((Ea0 & Hgzf2) & Hfresh2 & Hmsg2 & Hout2) & Hwb2 & Hu2 & _ & _ & Hx2 & Hr0 & Hsz2 & _ & Hszr
                       & Hai2 & _ & Hec2).
      cbn [fst snd] in Ea0, Hgzf2, Hfresh2, Hmsg2, Hout2, Hwb2, Hu2, Hx2, Hr0, Hsz2, Hszr, Hai2, Henv2, Hlive2, Hbd2,
                       LK2.
      rewrite gzw_wz in Ea0. subst e0.
      pose proof (Hszr Hsz) as Er1. subst r1.
      destruct (Hr0 eq_refl) as [Exp2 Esk2].
      replace (ret_pc (wz VP_RZ)) with (wz VP_RZ) in HC3 by (symmetry; apply ret_pc_even; unfold VP_RZ; lia).
      cbv beta iota. change (0 =? -1) with false. cbv iota.
      destruct Hwb2 as (Emd2 & Efd2 & Hsr2 & Hsi2 & Hsw2).
      destruct (Hsr2 Hsrc Hroomg) as [Hsrc2 Hroom2].
      assert (Hmw2 : g_mode g1 = GZ_WRITE) by (rewrite Emd2; exact Hmw).
      assert (Hsz2n : g_size g1 <> 0) by (rewrite (Hsz2 Hsz); exact Hsz).
      assert (Hapi2 : api_ok (Some g1)).
      { apply api_of_wA; [exact Hmw2| exact Hfresh2| exact Hmsg2| exact Hout2| exact Hsrc2| exact Hroom2
                         | intros Hn; exfalso; exact (Hn Hai2)| exact (Hsi2 Hsin)| exact (Hsw2 Hszw)]. }
      assert (HW2 : VPI 0 Σ Σ2 c s st2 m m2 lo sp tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
      { subst A.
        apply (vp_callback (api_ok (Some g)) 0 0 ERRNO_IV Σ Σc Σ2 c s st st2 m mm m2 lo sp tp g0 g g1 ra s0 s1 s2 s3 s4 s5
                 s6 s7 s8 s9 s10 s11 HW Hlo128 Hsp63 HTPl (fun _ Hq => Hq) vp_out_errno Henv2 Hlive2 Hcl2 Hcf2 Hbd2 Hfr2
                 ART2 MI2 STK2 FRS2 SP2 VS2 LK2 Hgzf2 Hapi2 Emd2 Efd2).
        - pose proof (gz_used_ok g Hgok) as Eu. clear - Hu2 Hu1 Eu. lia.
        - clear - Hx1 Hx2. lia.
        - apply sz_keep_of; [exact Emd2| exact Hsz2| intros E; exfalso; exact (Hsz E)| exact Hx2].
        - exact Hec2. }
      assert (Hskp2 : gz_skp g1 = 0) by (unfold gz_skp; rewrite Esk2; destruct (g_seek g1 =? 0); reflexivity).
      assert (CRv : rt_credit RT Σ - CP + (gz_PhiN C KC phi g1 + KC + (C + KC) * zlen out) <= rt_credit RT Σ2).
      { assert (E : cr_back C KC phi g1 = gz_PhiN C KC phi g1).
        { unfold cr_back, gz_Phi, gz_pot, gz_pend, gz_PhiN. rewrite Hskp2. ring. }
        rewrite E, Ecz in CR2. clear - CR CR2. lia. }
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true
                (asta_pin RT Σ2 _ _ cf2 HC3)).
      { intros ms <-. eapply (vp_w5s A); first [exact MI2 | exact HAp0 | exact HA8 | exact HAh]. }
      intros c4 HA4x. destruct (ASTA_unpack RT Σ2 _ _ c4 HA4x) as (ms4 & (b1' & ->) & HA4). clear HA4x.
      subst A.
      exact (vp_from_v CP Σ Σ2 c s st2 m m2 lo g0 g1 fmt args slots out Fm VA (fun _ => True) (cfg_model cf2) c4 ra sp gp
               tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz VP_RZ) v0 v1 v2 (wz 0) b1' e2 e3 e4 e5 e6 e7 x4 x6 x7 x11
               v3 v4 v5 v6 FF2 fc2 fdfs_only_true mat_stable_true Henv HART Hcall Hlo Hsp Hceil Hfk Hcr Hroom Hfmt Hva
               Hpl Hlit HBs Hgv Hsh Hol HW2 Hsz2n Hskp2 CRv ltac:(clear - LVM LV2; lia) ltac:(clear - LV LV2; lia) Hfc2
               HA4).
Qed.

(** The model after gz_error. *)
Definition vp_rest (g : G) (fmt : list Z) (args : list gz_arg) : M St (option G * Z) :=
  gbind gops (if g_size g =? 0 then gz_init gops g else gret gops (g, 0)) (fun x => let '(gi, r0) := x in
    if r0 =? -1 then gret gops (Some gi, g_err gi) else vp_skp gi fmt args).

(** From gz_error's return [VP_RE]: nothing allocated: gz_init(state) by [HINIT] (-1: the handle's err, to the
    caller); then [vp_from_s].  The credit: gz_init's part twice (gzflush's form), the potential, [KC], the
    text's. *)
Lemma vp_from_re : forall (CP : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm : mem) (lo : Z) (g0 g : G)
    (fmt : list Z) (args : list gz_arg) (slots : list word) (out : list Z) (Fm VA : Z)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x4 x5 x6 x7 x10 x11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  fdfs_only PMc -> mat_stable PMc ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g0)) sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo <= bv_unsigned sp - stack_of FGzvprintf -> bv_unsigned sp mod 16 = 0 ->
  bv_unsigned sp <= rt_ceil RT Σ -> (length (rt_frames RT Σ) + fk_of FGzvprintf <= FRAMES_MAX)%nat ->
  CP <= rt_credit RT Σ ->
  gz_room (Some g0) GzPrintf.SN_TEXT_MAX ->
  IcptSnA.fmt_inA asegs m Fm VA fmt -> GzPrintf.vargs asegs m (bv_unsigned sp) VA slots args ->
  IcptSnA.vsn_placeA Fm VA fmt slots args ->
  (IcptSnA.fmt_atA asegs Fm fmt -> exists L k, In (L, k) ACC_LITS /\ L <= Fm /\ Fm + zlen fmt + 1 <= L + k) ->
  Forall (fun '(B, n) => 0 < n -> acc asegs m B n /\ rng_class RT Σ B n)
    ((Fm, zlen fmt + 1) :: IcptSnA.str_bufs slots args) ->
  gvsnprintf gops fmt args = Some out -> IcptSnA.vsn_shapeA fmt args -> zlen out <= GzPrintf.SN_TEXT_MAX ->
  VPI 0 Σ Σc c s st m mm lo sp tp g0 g ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
  rt_credit RT Σ - CP + (2 * cr_alloc C PHI0 (cr_of FGz_init) g + gz_Phi C KC phi g + KC + (C + KC) * zlen out)
    <= rt_credit RT Σc ->
  Z.of_nat (length (rt_live RT Σc)) + Z.of_nat (lv_of FGz_init) <= LIVE_MAX ->
  (length (rt_live RT Σc) + lv_of FGz_init <= length (rt_live RT Σ) + lv_of FGzvprintf)%nat ->
  frm0 fc ->
  ASTA RT Σc (pin PMc mo0)
    (eq (MS (mkR rr (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 (wz (addr (g_self g0) + 120)) (wz (addr (g_self g0)))
                 a0 a1 a2 a3 a4 a5 a6 a7 (wz VA) (wz Fm) x4 x5 x6 x7
                 (wz ((addr (g_self g0) + 120) ≫ 3 + SHB)) (wz SHB) x10 x11 t3 t4 t5 t6)
            F (wz VP_RE) fc None mm (seg_rom asegs))) cf ->
  implMA asegs node nstep obsF (vp_rest g fmt args) st
    (vp_Q CP Σ c s m lo (Some g0) (addr (g_self g0)) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf.
Proof.
  intros CP Σ Σc c s st m mm lo g0 g fmt args slots out Fm VA PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
         s11 rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x4 x5 x6 x7 x10 x11 t3 t4 t5 t6 F fc
         Hfdo Hms Henv HART Hcall Hlo Hsp Hceil Hfk Hcr Hroom Hfmt Hva Hpl Hlit HBs Hgv Hsh Hol HW CR LVMi LVi
         Hfc HA.
  pose proof HW as ((Henv1 & Htp & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hgzf1 & ART1 & MI1 & STK1 & _
                    & FRS1 & SP1 & VS1 & LK1 & Hapi1 & Emd1 & Hmw0 & Efd1 & Hu1 & Hx1 & Hwr1 & Hszk1 & Hec1).
  pose proof Henv as (Henv0 & _).
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  assert (HTPl : TP_A < lo) by (unfold TP_A, SEGTOP_A, STACK_WIN in *; lia).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo128 : lo + 128 <= bv_unsigned sp) by (clear - Hlo Hstk_rt; lia).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -128)) = bv_unsigned sp + -128) by (apply unsigned_lit; lia).
  assert (E16 : (bv_unsigned sp + -128) mod 16 = 0).
  { replace (bv_unsigned sp + -128) with (bv_unsigned sp + (-8) * 16) by lia. rewrite Z.mod_add by lia. exact Hsp. }
  assert (LOWc : rt_sp0 RT Σc - STACK_WIN <= lo) by (rewrite SP1; exact Hsp0).
  assert (Hmw : g_mode g = GZ_WRITE) by (rewrite Emd1; exact Hmw0).
  destruct (Hapi1 g eq_refl) as (Hsrc & Hwa & _).
  destruct (Hwa Hmw) as (Hfresh & Hroomg & Hsin & Hmsg & Hout & Hflat & Hszw).
  pose proof Hgzf1 as Hgc. destruct Hgc as [[Hfile Hrel] Hok]. cbn in Hfile.
  destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  assert (OLn : 0 <= (C + KC) * zlen out) by (apply Z.mul_nonneg_nonneg; [clear - HC HKC; lia| unfold zlen; lia]).
  assert (HCP0 : 0 <= C * PHI0) by (apply Z.mul_nonneg_nonneg; [exact HC| exact HPHI0]).
  destruct Hfks as (Hfke & Hfki & Hfkz).
  remember (addr (g_self g0)) as A eqn:EA.
  assert (INA : In (A, 248) (rt_live RT Σc)).
  { rewrite Forall_forall in Hlive1. pose proof (Hlive1 _ (or_introl eq_refl)) as Xl. cbn [fst snd] in Xl.
    rewrite <- Hfile in Xl. exact Xl. }
  pose proof (af_live_range RT AF Σc mm _ _ ART1 INA) as (HAp0 & HAe & _).
  pose proof (af_sp0_range RT AF Σc mm ART1) as SP0Rc.
  pose proof (Halign _ _ _ _ _ _ _ Henv1) as HAL. inversion HAL as [|iv0 l0 HA8 _]. cbn [fst] in HA8.
  rewrite <- Hfile in HA8.
  assert (HAh : A + 248 < 2 ^ 47) by (clear - HAe SP0Rc; unfold USTACK_TOP, STACK_WIN in *; lia).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & _).
  unfold vp_rest.
  destruct (Z.eqb_spec (g_size g) 0) as [Hs0|Hsn].
  - (* nothing allocated: gz_init(state) *)
    pose proof Hhead as Hh0. unfold head_cells in Hh0. rewrite Hs0 in Hh0.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf Hms HA).
    { intros ms <-. eapply (vp_w2i RT AF A) with (seek := g_seek g);
        first [exact HAp0 | exact HA8 | exact HAh | exact ART1 | exact INA | exact Hh0 | exact MI1]. }
    intros c2 HA2x. destruct (ASTA_unpack RT Σc _ _ c2 HA2x) as (ms2 & (b1 & ->) & HA2). clear HA2x.
    destruct (proj1 Hfresh Hs0) as (Hain0 & Hz0).
    assert (Hout0 : g_direct g <> 0 -> b_ptr (g_out g) = None) by (intros Hd; exact (proj1 (proj2 Hfresh Hd))).
    pose proof (HINIT g A Hs0 Hmw Hain0 Hz0 Hout0 Hmsg) as HI. unfold gz_contract_A, call_contract_A in HI.
    rewrite Hpci in HI.
    pose proof CR as CR0. unfold cr_alloc in CR0. rewrite (proj2 (Z.eqb_eq (g_size g) 0) Hs0) in CR0.
    pose proof (gz_Phi_nonneg C KC phi HC HKC Hphi g ltac:(clear - Hain; lia) ltac:(clear - Hskip; lia)) as HPg.
    rewrite gbind_mbind.
    eapply implMA_bind. all: first [exact obsF_sym' | exact obsF_trans' | exact Hnobs | idtac].
    { eapply vp_implMA_path. eapply HI. 15: exact HA2.
      - exact (conj Henv1 (conj Htp (conj Hlive1 (conj Hcl1 (conj Hcf1 Hbd1))))).
      - split; [exact Hgzf1| reflexivity].
      - constructor.
      - rewrite Esp. clear - Hlo Hstk_i. lia.
      - rewrite Esp. exact E16.
      - exact Hfc.
      - exact (pin_fdfs_only PMc mo0 Hfdo).
      - exact (pin_mat_stable PMc mo0 Hms).
      - exact ART1.
      - split; [rewrite Esp; exact STK1|]. split; [exact LOWc|].
        split; [rewrite Esp; unfold RT_STACK; clear - Hlo Hstk_rt; lia|]. split; [rewrite Esp; clear - Htop; lia|].
        rewrite Esp. exact E16.
      - rewrite Esp, (rt_ceil_vsh RT Σ Σc VS1). clear - Hceil. lia.
      - rewrite FRS1. clear - Hfk Hfki. lia.
      - clear - CR0 Hcr OLn HKC HPg HCP0 Hcri. lia.
      - exact LVMi. }
    intros [gi r0] st2 cf2 ((mop & trp & mo1p & Hrun) & (Σ2 & HAs2 & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2)).
    pose proof (vp_init_want g st mop trp gi r0 st2 mo1p Hrun) as Hsw0.
    destruct (asta_eq RT Σ2 _ _ cf2 HAs2) as (ms3 & (Hpost & Haft) & HC3).
    destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                       -> & Hfc2 & (Henv2 & _ & Hlive2 & Hcl2 & Hcf2 & Hbd2) & Hfr2 & Hkp2 & HR2).
    destruct Haft as (ART2 & MI2 & STK2). rewrite Esp in STK2. cbn [ms_mem] in ART2, MI2, STK2.
    destruct HR2 as (((Ea0 & Hgzf2) & Hfresh2 & Hmsg2 & Hout2) & Hrc & Efd2 & Emd2 & Eai2 & Epos2 & Eseek2 & Eskip2
                     & Esrc2 & Edir2 & Ephi2).
    cbn [fst snd] in Ea0, Hgzf2, Hfresh2, Hmsg2, Hout2, Hrc, Efd2, Emd2, Eai2, Epos2, Eseek2, Eskip2, Esrc2, Edir2,
                     Ephi2, Henv2, Hlive2, Hbd2, LK2.
    rewrite gzw_wz in Ea0. subst e0.
    replace (ret_pc (wz VP_RI)) with (wz VP_RI) in HC3 by (symmetry; apply ret_pc_even; unfold VP_RI; lia).
    cbv beta iota.
    assert (Hmw2 : g_mode gi = GZ_WRITE) by (rewrite Emd2; exact Hmw).
    assert (Hai2 : s_ain (g_strm gi) = 0) by (rewrite Eai2; exact Hain0).
    assert (Eu2 : gz_used gi = gz_used g) by (unfold gz_used; rewrite Epos2, Eseek2, Eskip2; reflexivity).
    assert (Ephg : gz_phi phi g = 0) by (unfold gz_phi; rewrite Hz0; reflexivity).
    assert (Epot : gz_Phi C KC phi gi = gz_Phi C KC phi g + C * gz_phi phi gi).
    { unfold gz_Phi, gz_pot, gz_pend, gz_skp, gz_ind. rewrite Eai2, Eseek2, Eskip2, Ephg. ring. }
    pose proof (Z.mul_le_mono_nonneg_l _ _ C HC Ephi2) as HCphi.
    assert (Hszw2 : size_want gi).
    { destruct Hrc as [[Er _]|[_ Es]]; [exact (Hsw0 Er)| left; rewrite Es; exact Hs0]. }
    assert (Hapi2 : api_ok (Some gi)).
    { apply api_of_wA; [exact Hmw2| exact Hfresh2| exact Hmsg2| exact Hout2
                       | intros Ha; exfalso; exact (Ha Hai2)| intros _ Ha; exfalso; exact (Ha Hai2)
                       | intros Ha; exfalso; exact (Ha Hai2)
                       | destruct Hsin as [off Eoff]; exists off; rewrite Esrc2; exact Eoff| exact Hszw2]. }
    assert (HW2 : VPI 0 Σ Σ2 c s st2 m m2 lo sp tp g0 gi ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
    { subst A.
      apply (vp_callback (api_ok (Some g)) 0 0 [] Σ Σc Σ2 c s st st2 m mm m2 lo sp tp g0 g gi ra s0 s1 s2 s3 s4 s5
               s6 s7 s8 s9 s10 s11 HW Hlo128 Hsp63 HTPl (fun _ _ => I) (fun _ _ => I) Henv2 Hlive2 Hcl2 Hcf2 Hbd2 Hfr2
               ART2 MI2 STK2 FRS2 SP2 VS2 LK2 Hgzf2 Hapi2 Emd2 Efd2).
      - rewrite Eu2. exact Hu1.
      - rewrite Epos2. exact Hx1.
      - apply sz_keep_of; [exact Emd2| intros Hn; exfalso; exact (Hn Hs0)| | rewrite Epos2; apply Z.le_refl].
        intros _. destruct Hrc as [[_ H8]|[_ Es]]; [right; exact H8| left; rewrite Es; exact Hs0].
      - exact (vp_errno_frame _ _ _ _ _ _ Hfr2 Hec1). }
    assert (CRi : rt_credit RT Σ - CP + (gz_Phi C KC phi gi + KC + (C + KC) * zlen out) <= rt_credit RT Σ2).
    { rewrite Epot. clear - CR0 CR2 HCphi HCP0 Hcri. lia. }
    destruct Hrc as [[Er0 Hsz8] | [Er0 Hszf]]; subst r0.
    + (* 0: the buffers set, on at the skip test *)
      change (0 =? -1) with false. cbv iota.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true
                (asta_pin RT Σ2 _ _ cf2 HC3)).
      { intros ms <-. eapply (vp_w3s A); first [exact MI2 | exact HAp0 | exact HA8 | exact HAh]. }
      intros c4 HA4x. destruct (ASTA_unpack RT Σ2 _ _ c4 HA4x) as (ms4 & (b1' & ->) & HA4). clear HA4x.
      subst A.
      exact (vp_from_s CP Σ Σ2 c s st2 m m2 lo g0 gi fmt args slots out Fm VA (fun _ => True) (cfg_model cf2) c4 ra sp gp
               tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz VP_RI) v0 v1 v2 (wz 0) b1' e2 e3 e4 e5 e6 e7 x4 x6 x7 x11
               v3 v4 v5 v6 FF2 fc2 fdfs_only_true mat_stable_true Henv HART Hcall Hlo Hsp Hceil Hfk Hcr Hroom Hfmt Hva
               Hpl Hlit HBs Hgv Hsh Hol HW2 ltac:(clear - Hsz8; lia) CRi ltac:(clear - LVMi LV2; lia)
               ltac:(clear - LVi LV2; lia) Hfc2 HA4).
    + (* -1: the handle's err, back to the caller *)
      change (-1 =? -1) with true. cbv iota. rewrite gret_mret.
      pose proof Hgzf2 as Hg2c. destruct Hg2c as [[Hfile2 Hrel2] Hok2]. cbn in Hfile2.
      destruct (Hok2 gi eq_refl) as [Hgok2 _].
      assert (Herr2 : - 2 ^ 31 <= g_err gi < 2 ^ 31).
      { pose proof Hgok2 as Hgo2. unfold gz_ok in Hgo2. unfold in_int in Hgo2. tauto. }
      destruct Hrel2 as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2 & ao2
                         & pad02 & pad12 & p12 & p22 & Hhead2 & _).
      assert (INA2 : In (A, 248) (rt_live RT Σ2)).
      { rewrite Forall_forall in Hlive2. pose proof (Hlive2 _ (or_introl eq_refl)) as Xl. cbn [fst snd] in Xl.
        rewrite <- Hfile2 in Xl. exact Xl. }
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true
                (asta_pin RT Σ2 _ _ cf2 HC3)).
      { intros ms <-. eapply (vp_w3f RT AF A) with (seek := g_seek gi) (pcr := VP_RI);
          first [exact HAp0 | exact HA8 | exact HAh | exact ART2 | exact INA2 | exact Hhead2 | exact MI2 | exact Herr2
                | (left; reflexivity)]. }
      intros c4 HA4x. destruct (ASTA_unpack RT Σ2 _ _ c4 HA4x) as (ms4 & (b1' & ->) & HA4). clear HA4x.
      subst A.
      eapply (vp_finish CP 0 (g_err gi) Σ Σ2 c s st2 m m2 lo g0 gi (fun _ => True) (cfg_model cf2) c4);
        [exact mat_stable_true| exact Henv0| exact HW2| (unfold GzPrintf.SN_TEXT_MAX; lia)| (clear - Herr2; lia)
        | | (clear - LVi LV2; lia)| exact Hfc2| exact Hlo128| exact Hsp63| exact HA4].
      rewrite (cr_backo_write C KC phi gi Hmw2). unfold cr_back. clear - CRi OLn HKC. lia.
  - (* the buffers exist *)
    rewrite gbind_mbind, gret_mret. apply (implMA_mret_bind nstep obsF). cbv beta iota.
    change (0 =? -1) with false. cbv iota.
    assert (CRs : rt_credit RT Σ - CP + (gz_Phi C KC phi g + KC + (C + KC) * zlen out) <= rt_credit RT Σc).
    { unfold cr_alloc in CR. rewrite (proj2 (Z.eqb_neq (g_size g) 0) Hsn) in CR. clear - CR. lia. }
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf Hms HA).
    { intros ms <-. eapply (vp_w2s RT AF A) with (seek := g_seek g);
        first [exact HAp0 | exact HA8 | exact HAh | exact ART1 | exact INA | exact Hhead | exact MI1
              | (clear - Hsize Hsn; lia)]. }
    intros c2 HA2x. destruct (ASTA_unpack RT Σc _ _ c2 HA2x) as (ms2 & (b0 & b1 & ->) & HA2). clear HA2x.
    subst A.
    exact (vp_from_s CP Σ Σc c s st m mm lo g0 g fmt args slots out Fm VA PMc mo0 c2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7
             s8 s9 s10 s11 rr t0 t1 t2 b0 b1 a2 a3 a4 a5 a6 a7 x4 x6 x7 x11 t3 t4 t5 t6 F fc Hfdo Hms Henv HART Hcall Hlo
             Hsp Hceil Hfk Hcr Hroom Hfmt Hva Hpl Hlit HBs Hgv Hsh Hol HW Hsn CRs ltac:(clear - LVMi; lia)
             ltac:(clear - LVi; lia) Hfc HA2).
Qed.

(** The Z_STREAM_ERROR returns (NULL, or a handle not writing): from the epilogue with -2 in a0 after the
    prologue's stores, at the entry's runtime, state and handle: the contract's post. *)
Lemma vp_serr : forall (CP : Z) (f : option G) (file : Z) (Σ : rts RT) (c : Cl) (s : St) (m m1 : mem) (lo : Z)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (r0 t0 t1 t2 x0 x1 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (j0 j1 j2 : list byte),
  mat_stable PMc ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned f) sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo + 128 <= bv_unsigned sp ->
  gzf s m file f -> api_ok f -> errno_cellA m -> cr_backo C KC phi f <= CP ->
  munch [(bv_unsigned sp - 128, bv_unsigned sp)] m m1 -> wmono asegs m m1 -> mem_inv asegs m1 ->
  rw_cells asegs m1 (bv_unsigned sp + -128) (vp_frame j0 j1 j2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  frm0 fc ->
  ASTA RT Σ (pin PMc mo0)
    (eq (MS (mkR r0 (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 x0 x1 (wz (-2)) a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6
                 x7 x8 x9 x10 x11 t3 t4 t5 t6)
            F (wz VP_EP) fc None m1 (seg_rom asegs))) cf ->
  implMA asegs node nstep obsF (mret (f, Z_STREAM_ERROR)) s
    (vp_Q CP Σ c s m lo f file ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf.
Proof.
  intros CP f file Σ c s m m1 lo PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         r0 t0 t1 t2 x0 x1 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 F fc j0 j1 j2
         Hms Henv HART Hcall Hlo128 Hf Hapi Hec Hcp MU1 WM1 MI1 FR1 Hfc HA.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof Hst as (Hlo0 & _ & _).
  pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  assert (HTPl : TP_A < lo) by (unfold TP_A, SEGTOP_A, STACK_WIN in *; lia).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -128)) = bv_unsigned sp + -128) by (apply unsigned_lit; lia).
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 _ lo HART Hsp0 MU1 WM1).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP in *. lia. }
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hssep.
  assert (Hk0 : keeps asegs (fp_of addr (owned f)) m m1).
  { apply (disj_all_keeps asegs _ _ m m1 MU1 WM1). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr (owned f)) m m1).
  { eapply munch_weaken; [| exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  pose proof (Lpush c s m m1 (owned f) sp (wz (bv_unsigned sp + -128)) tp lo Henv0 ltac:(rewrite Esp; lia) MUo
                WM1 MI1) as Henv1.
  destruct (Lown c s m m1 (owned f) sp tp lo Henv0 MUo WM1 MI1) as [_ Hfr0].
  pose proof (Lstk _ _ _ _ _ _ _ Henv1) as STK1. rewrite Esp in STK1.
  assert (Hec1 : errno_cellA m1).
  { apply (errno_munch m m1 _ Hec MU1 WM1). cbn [disjoint_from]. split; [| exact I]. unfold TP_A in *. lia. }
  assert (Hf1 : match f with Some _ => gzf s m1 file f | None => True end).
  { destruct f as [g|]; [| exact I].
    pose proof Hf as [[Hfile _] _]. cbn in Hfile. subst file.
    exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m1 _ g Hf
             (proj1 (Hapi g eq_refl)) Hk0). }
  apply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc mo0 _
           (vp_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file (f, Z_STREAM_ERROR) s) cf Hms HA).
  - intros ms <-.
    apply (vp_exit f file (f, Z_STREAM_ERROR) Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s m m1 lo
             r0 t0 t1 t2 x0 x1 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 F fc j0 j1 j2
             Henv0 Henv1 Htp Hlive Hcl Hcf Hbd (Lmono c s s m m1 sp sp [] ERRNO_IV Hfr0 (Z.le_refl _) (fun _ _ => I))
             FR1 ART1 MI1 STK1); [| exact (sz_keep_refl f)| exact Hec1| exact Hfc| exact Hlo128| exact Hsp63].
    split; [split; [rewrite gzw_wz; reflexivity| exact Hf1]|]. cbn [fst snd].
    split; [unfold Z_STREAM_ERROR; lia|]. split; [apply gz_step_same; unfold GzPrintf.SN_TEXT_MAX; lia| exact Hapi].
  - intros c' Hun. destruct (asta_unpin RT Σ PMc mo0 _ c' Hun) as [HA' _].
    exists Σ. split; [exact (asta_true RT Σ PMc _ c' HA')|]. split; [reflexivity|].
    split; [cbn [fst]; clear - Hcp; lia|]. split; [reflexivity|]. split; [reflexivity|].
    split; [lia| exact (live_keep_refl _ _ _)].
Qed.

Hypothesis Hpc : pc_of FGzvprintf = VP.

(** GzWrite's gzvprintf on a live handle, as its entry test, gz_error and [vp_rest]. *)
Lemma vp_model : forall (g : G) (fmt : list Z) (args : list gz_arg),
  gzvprintf gops gfuel (Some g) fmt args
  = (if not_writing g then gret gops (Some g, Z_STREAM_ERROR)
     else gbind gops (gz_error gops g Z_OK None) (fun g' => vp_rest g' fmt args)).
Proof. intros g fmt args. reflexivity. Qed.

(** gzvprintf's contract on the ASan image at zlib 1.4, in the refund form. *)
Theorem gzvprintf_okA : gzvprintf_stmtAr gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                          iblocks env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Proof.
  unfold gzvprintf_stmtAr, call_contract_Ar. intros f file Fm VA fmt args slots out Hgv Hsh Hol Hroom Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv (Hat & Hfmt & Ha1 & Ha2 & Hva & Hpl & Hlit & Hwok & Hec) HBs Hlo Hsp Hfc Hfdo Hms
         HART Hcall Hceil Hfk Hcr Hlvr HA.
  subst a1 a2. pose proof Hat as [Hf Ha0]. subst a0.
  rewrite Hpc in HA. pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  pose proof (af_sp0_win RT AF Σ m HART) as SPW.
  assert (HTPl : TP_A < lo) by (unfold TP_A, SEGTOP_A, STACK_WIN in *; lia).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo128 : lo + 128 <= bv_unsigned sp) by (clear - Hlo Hstk_rt; lia).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -128)) = bv_unsigned sp + -128) by (apply unsigned_lit; lia).
  assert (E16 : (bv_unsigned sp + -128) mod 16 = 0).
  { replace (bv_unsigned sp + -128) with (bv_unsigned sp + (-8) * 16) by lia. rewrite Z.mod_add by lia. exact Hsp. }
  assert (Hlo7 : 0x7fff7f800000 <= lo) by (clear - Hsp0 SPW; unfold STACK_WIN in *; lia).
  assert (ESP : sp = wz (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (OLn : 0 <= (C + KC) * zlen out) by (apply Z.mul_nonneg_nonneg; [clear - HC HKC; lia| unfold zlen; lia]).
  destruct Hfks as (Hfke & Hfki & Hfkz).
  remember (cr_flusho C KC phi PHI0 (cr_of FGz_init) f + (C + KC) * zlen out + 2 * cr_of FGz_error) as CP eqn:ECP.
  change (implMA asegs node nstep obsF (gzvprintf gops gfuel f fmt args) s
            (vp_Q CP Σ c s m lo f file ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf).
  assert (Hcpb : cr_backo C KC phi f <= CP).
  { pose proof (cr_backo_le_flush C KC phi PHI0 HC HKC HPHI0 (cr_of FGz_init) f Hcri) as Hb. rewrite ECP.
    clear - Hb OLn Hcre. lia. }
  (* the Z_STREAM_ERROR returns *)
  assert (Hexit : (forall g, f = Some g -> not_writing g = true) ->
                  implMA asegs node nstep obsF (gret gops (f, Z_STREAM_ERROR)) s
                    (vp_Q CP Σ c s m lo f file ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf).
  { intros Hx. rewrite gret_mret. destruct f as [g|].
    - (* a handle not writing *)
      pose proof Hf as [[Hfile Hrel] Hok]. cbn in Hfile. subst file.
      destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]]. pose proof Hgok as Hgo. gz_ok_parts Hgo.
      assert (INA : In (addr (g_self g), 248) (rt_live RT Σ)) by (inversion Hlive; assumption).
      pose proof (af_live_range RT AF Σ m _ _ HART INA) as (HAp0 & HAe & _).
      pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|iv0 l0 HA8 _]. cbn [fst] in HA8.
      assert (HAlo : addr (g_self g) + 248 <= lo) by (clear - HAe Hsp0; lia).
      assert (HAh : addr (g_self g) + 248 < 2 ^ 47) by (clear - HAe SP0R; unfold USTACK_TOP, STACK_WIN in *; lia).
      destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0
                        & pad1 & p1 & p2 & Hhead & _).
      destruct (vp_pads g m _ nxt inp outp start skip how eof past rst pad0 pad1 Hhead) as (LP0 & LP1 & HAG).
      pose proof (Hx g eq_refl) as Hnw.
      assert (HN : g_mode g <> GZ_WRITE \/ (g_err g <> 0 /\ g_again g = 0)).
      { unfold not_writing in Hnw. apply orb_true_iff in Hnw as [Hq1|Hq2].
        - left. apply negb_true_iff, Z.eqb_neq in Hq1. exact Hq1.
        - right. apply andb_true_iff in Hq2 as [Hq2 Hq3]. apply negb_true_iff, Z.eqb_neq in Hq2.
          apply Z.eqb_eq in Hq3. exact (conj Hq2 Hq3). }
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _ _ cf Hms HAp).
      { intros ms <-. eapply (evt_eq asegs);
          [| eapply (vp_w0x RT AF (addr (g_self g))) with (seek := g_seek g) (usp := bv_unsigned sp) (lo := lo);
               first [exact HAp0 | exact HA8 | exact HAh | exact HART | exact Hsp0 | exact INA | exact Hst | exact Htop
                     | exact Hlo7 | exact HAlo | exact (af_client_consts RT AF Σ m HART) | exact Hhead | exact LP0
                     | exact LP1 | exact HAG | exact HN | exact MI | (clear - Hlo128; lia)
                     | (clear - Hmode; unfold in_int in Hmode; lia) | (clear - Herr; unfold in_int in Herr; lia)
                     | (clear - Hagain; unfold in_int in Hagain; lia)]].
        rewrite <- ESP. reflexivity. }
      intros c2 HA2x.
      destruct (ASTA_unpack RT Σ _ _ c2 HA2x)
        as (ms2 & (m1 & j0 & j1 & j2 & r0 & u0 & u1 & u2 & x0 & x1 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x2 & x3 & x4
                   & x5 & x6 & x7 & x8 & x9 & x10 & x11 & u3 & u4 & u5 & u6 & -> & FR1 & ST1 & MU1 & WM1 & MI1) & HA2).
      clear HA2x.
      exact (vp_serr CP (Some g) (addr (g_self g)) Σ c s m m1 lo PMc (cfg_model cf) c2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6
               s7 s8 s9 s10 s11 r0 u0 u1 u2 x0 x1 b1 b2 b3 b4 b5 b6 b7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 u3 u4 u5 u6 F fc
               j0 j1 j2 Hms Henv HART Hcall Hlo128 Hf Hapi Hec Hcpb MU1 WM1 MI1 FR1 Hfc HA2).
    - (* NULL *)
      pose proof Hf as [Hfile _]. cbn in Hfile. subst file.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _ _ cf Hms HAp).
      { intros ms <-. eapply (evt_eq asegs);
          [| eapply (vp_w0null RT AF) with (usp := bv_unsigned sp) (lo := lo);
               first [exact HART | exact Hsp0 | exact Hst | exact Htop | exact Hlo7 | exact MI
                     | (clear - Hlo128; lia)]].
        rewrite <- ESP. reflexivity. }
      intros c2 HA2x.
      destruct (ASTA_unpack RT Σ _ _ c2 HA2x)
        as (ms2 & (m1 & j0 & j1 & j2 & r0 & u0 & u1 & u2 & x0 & x1 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x2 & x3 & x4
                   & x5 & x6 & x7 & x8 & x9 & x10 & x11 & u3 & u4 & u5 & u6 & -> & FR1 & ST1 & MU1 & WM1 & MI1) & HA2).
      clear HA2x.
      exact (vp_serr CP None 0 Σ c s m m1 lo PMc (cfg_model cf) c2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6
               s7 s8 s9 s10 s11 r0 u0 u1 u2 x0 x1 b1 b2 b3 b4 b5 b6 b7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 u3 u4 u5 u6 F fc
               j0 j1 j2 Hms Henv HART Hcall Hlo128 Hf Hapi Hec Hcpb MU1 WM1 MI1 FR1 Hfc HA2). }
  destruct f as [g|]; [| apply Hexit; intros g E; discriminate E].
  rewrite vp_model.
  destruct (not_writing g) eqn:Hnw; [apply Hexit; intros g' E; inversion E; subst g'; exact Hnw|].
  clear Hexit.
  assert (Hmw : g_mode g = GZ_WRITE).
  { unfold not_writing in Hnw. apply orb_false_iff in Hnw as [Hq1 _]. apply negb_false_iff in Hq1.
    apply Z.eqb_eq in Hq1. exact Hq1. }
  assert (Hstall : g_err g = 0 \/ g_again g <> 0).
  { unfold not_writing in Hnw. apply orb_false_iff in Hnw as [_ Hq2]. apply andb_false_iff in Hq2 as [Hq2|Hq2].
    - left. apply negb_false_iff in Hq2. apply Z.eqb_eq in Hq2. exact Hq2.
    - right. apply Z.eqb_neq in Hq2. exact Hq2. }
  pose proof Hf as [[Hfile Hrel] Hok]. cbn in Hfile. subst file.
  destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
  destruct (Hwa Hmw) as (Hfresh & Hroomg & Hsin & Hmsg & Hout & Hflat & Hszw).
  assert (INA : In (addr (g_self g), 248) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (af_live_range RT AF Σ m _ _ HART INA) as (HAp0 & HAe & _).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|iv0 l0 HA8 _]. cbn [fst] in HA8.
  assert (HAlo : addr (g_self g) + 248 <= lo) by (clear - HAe Hsp0; lia).
  assert (HAh : addr (g_self g) + 248 < 2 ^ 47) by (clear - HAe SP0R; unfold USTACK_TOP, STACK_WIN in *; lia).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0
                    & pad1 & p1 & p2 & Hhead & _).
  destruct (vp_pads g m _ nxt inp outp start skip how eof past rst pad0 pad1 Hhead) as (LP0 & LP1 & HAG).
  assert (Hhead0 : rw_cells asegs m (addr (g_self g))
            (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) GZ_WRITE (g_fd g) (addr (fst (g_path g))) (g_size g)
               (g_want g) inp outp (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip
               (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1)) by (rewrite <- Hmw; exact Hhead).
  (* the walk to gz_error's entry *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _ _ cf Hms HAp).
  { intros ms <-. eapply (evt_eq asegs);
      [| eapply (vp_w0e RT AF (addr (g_self g))) with (seek := g_seek g) (usp := bv_unsigned sp) (lo := lo);
           first [exact HAp0 | exact HA8 | exact HAh | exact HART | exact Hsp0 | exact INA | exact Hst | exact Htop
                 | exact Hlo7 | exact HAlo | exact (af_client_consts RT AF Σ m HART) | exact Hhead0 | exact LP0
                 | exact LP1 | exact HAG | exact Hstall | exact MI | (clear - Hlo128; lia)
                 | (clear - Herr; unfold in_int in Herr; lia) | (clear - Hagain; unfold in_int in Hagain; lia)]].
    rewrite <- ESP. reflexivity. }
  intros c2 HA2x.
  destruct (ASTA_unpack RT Σ _ _ c2 HA2x)
    as (ms2 & (m1 & j0 & j1 & j2 & u0 & u1 & u2 & u3 & u4 & u5 & u6 & -> & FR1 & ST1 & MU1 & WM1 & MI1) & HA2).
  clear HA2x.
  pose proof (vp_enter Σ c s m m1 lo sp tp g ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j1 j2 Henv HART Hcall Hlo128
                Hf Hapi Hmw (Hwok g eq_refl Hmw) Hec MU1 WM1 MI1 FR1) as HW1.
  pose proof HW1 as ((Henv1 & _ & _ & _ & _ & _) & Hfr1 & Hgzf1 & ART1 & _ & STK1 & _ & _ & _ & _ & _ & _
                     & _ & _ & _ & _ & _ & _ & _ & Hec1).
  pose proof Hgzf1 as [[_ Hrel1] _].
  destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1
                     & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfld1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
  pose proof Hmem1 as (_ & _ & _ & Hmpath1 & _).
  (* gz_error's premises (PGzflushA's): the blocks it keeps, apart from the state block; at most 9 *)
  assert (Hwin : forall iv, In iv (fp_of addr (wrest dblocks iblocks g)) ->
                            In iv (fp_of addr (gz_owned dblocks iblocks g))).
  { intros iv Hiv. unfold wrest, gz_owned, fp_of in Hiv |- *. rewrite !map_app in Hiv. rewrite !map_app.
    cbn [map] in Hiv |- *. rewrite map_app.
    apply in_app_or in Hiv. apply in_or_app. destruct Hiv as [Hiv|Hiv]; [left; exact Hiv|]. right.
    destruct Hiv as [Hiv|Hiv]; [left; exact Hiv|]. right. apply in_or_app. right. exact Hiv. }
  assert (Hsep : Forall (fun iv => addr (g_self g) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g))
                   (fp_of addr (wrest dblocks iblocks g))).
  { apply Forall_forall. intros iv Hiv. pose proof Hdisj1 as Hd0. unfold gz_fp, gz_allocs in Hd0.
    cbn [fp_of map ivs_disjoint] in Hd0.
    destruct Hd0 as [Hd _]. rewrite Forall_forall in Hd. exact (Hd iv (Hwin iv Hiv)). }
  assert (Hmr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs Em. pose proof Hrng1 as Hrng0. rewrite Forall_forall in Hrng0.
    assert (Hin : In (addr p, addr p + (zlen bs + 1)) (gz_fp addr dblocks iblocks g)).
    { unfold gz_fp, gz_allocs, gz_owned, fp_of. rewrite Em. cbn [map]. right. rewrite map_app. apply in_or_app.
      right. cbn [map app]. right. left. reflexivity. }
    pose proof (Hrng0 _ Hin) as Hr. cbn [fst snd] in Hr. assert (0 <= zlen bs) by (unfold zlen; lia). lia. }
  assert (Hlen9 : (length (wrest dblocks iblocks g) <= 9)%nat).
  { unfold wrest, z_allocs. rewrite length_app. cbn [length].
    assert (Hb : Nat.le (length (if g_size g =? 0 then (@nil (ptr * Z))
                                 else buf_allocs (g_in g) ++ buf_allocs (g_out g))) 2%nat).
    { destruct (g_size g =? 0); [cbn; lia|]. rewrite length_app. unfold buf_allocs.
      destruct (b_ptr (g_in g)), (b_ptr (g_out g)); cbn; lia. }
    destruct (s_z (g_strm g)) as [|d|i]; [cbn| pose proof (Hdblen d)| pose proof (Hiblen i)]; lia. }
  pose proof (HERR g Z_OK None 0 (wrest dblocks iblocks g) nxt1 inp1 outp1 start1 skip1 how1 eof1 past1 rst1 pad01 pad11
                ltac:(unfold in_int, Z_OK; lia) Herr Hnz Hhi
                Hplen ltac:(unfold wrest; apply in_or_app; right; left; reflexivity) Hlen9 Hsep Hmsg Hmr) as HE.
  cbv zeta in HE. rewrite Hpce in HE.
  pose proof (cr_flusho_nonneg C KC phi PHI0 HC HKC Hphi HPHI0 (cr_of FGz_init) g Hcri ltac:(clear - Hain; lia)
                ltac:(clear - Hskip; lia)) as HCF0.
  rewrite gbind_mbind.
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  16: exact HA2.
  { exact HE. }
  { split; [exact (Lperm _ _ _ _ _ _ _ _ (wrest_perm _ _ g) Henv1)|]. split; [exact Htp|].
    split; [exact (Permutation_Forall (wrest_perm _ _ g) Hlive)|]. split; [exact Hcl|]. split; [exact Hcf|].
    rewrite <- (Permutation_length (wrest_perm _ _ g)). exact Hbd. }
  { split; [exact Hhead1|]. split; [split; [exact (proj1 Hmpath1)| exact Hpath]|]. split; [reflexivity|].
    split; [rewrite gzw_wz; reflexivity| reflexivity]. }
  { constructor. }
  { rewrite Esp. clear - Hlo Hstk_e. lia. }
  { rewrite Esp. exact E16. }
  { exact Hfc. }
  { exact (pin_fdfs_only PMc (cfg_model cf) Hfdo). }
  { exact (pin_mat_stable PMc (cfg_model cf) Hms). }
  { exact ART1. }
  { split; [rewrite Esp; exact STK1|]. split; [exact Hsp0|].
    split; [rewrite Esp; unfold RT_STACK; clear - Hlo Hstk_rt; lia|]. split; [rewrite Esp; clear - Htop; lia|].
    rewrite Esp. exact E16. }
  { rewrite Esp. clear - Hceil. lia. }
  { clear - Hfk Hfke. lia. }
  { rewrite ECP in Hcr. clear - Hcr HCF0 OLn Hcre. lia. }
  { clear - Hlvr Hlvs. lia. }
  intros g' st1 cf1 (Σ2 & HAs2 & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2).
  destruct (asta_eq RT Σ2 _ _ cf1 HAs2) as (ms3 & (Hpost & Haft) & HC2').
  destruct Hpost as (v0 & v1 & v2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                     -> & Hfc2 & (Henv2 & _ & Hlive2 & Hcl2 & Hcf2 & Hbd2) & Hfr2 & Hkp2 & HR2).
  destruct Haft as (ART2 & MI2 & STK2). rewrite Esp in STK2. cbn [ms_mem] in ART2, MI2, STK2.
  destruct HR2 as (Her & Hmok' & Hnone & Hhead' & _).
  pose proof (Hnone eq_refl) as Hnm.
  replace (ret_pc (wz VP_RE)) with (wz VP_RE) in HC2' by (symmetry; apply ret_pc_even; unfold VP_RE; lia).
  (* the handle after gz_error: related at the new memory, in range, the API invariant kept *)
  pose proof (rel_err_gw addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m1 m2 g g' Z_OK
                nxt1 inp1 outp1 start1 skip1 ni1 no1 ti1 to1 how1 eof1 past1 rst1 ao1 pad01 pad11 p11 p21
                Hmw Hsrc Hzs1 Hfld1 Hmem1 Hz1 Hdisj1 Hrng1 Hkp2 Her Hnm Hhead') as Hrel2.
  pose proof (vp_gz_ok_err g g' Z_OK Hgok Her ltac:(unfold in_int, Z_OK; lia)) as Hgok'.
  pose proof (api_err_w g g' Z_OK Hapi Hmw Hmok' Her) as Hapi'.
  destruct Her as (h' & e' & mg' & Eg' & He' & Hh'). subst g'. cbn in Hnm. subst mg'.
  set (g' := set_msg None (set_err e' (set_have h' g))) in *.
  assert (HPg : Permutation ((g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ wrest dblocks iblocks g) (owned (Some g'))).
  { change (g_self g') with (g_self g) at 1. apply (wrest_perm' _ _ g g'); reflexivity. }
  pose proof (live_keep_perm_r _ _ _ _ _ _ HPg (live_keep_perm_l _ _ _ _ _ _ (wrest_perm _ _ g) LK2)) as LK2'.
  assert (Hgzf2 : gzf st1 m2 (addr (g_self g)) (Some g')).
  { split; [split; [reflexivity| exact Hrel2]|].
    intros gq Eq. inversion Eq; subst gq. split; [exact Hgok'| split; [exact Hnz| exact Hhi]]. }
  assert (HW2 : VPI 0 Σ Σ2 c s st1 m m2 lo sp tp g g' ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  { apply (vp_callback (api_ok (Some g)) 0 0 [] Σ Σ Σ2 c s s st1 m m1 m2 lo sp tp g g g' ra s0 s1 s2 s3 s4 s5 s6 s7 s8
             s9 s10 s11 HW1 Hlo128 Hsp63 HTPl (fun _ _ => I) (fun _ _ => I) (Lperm _ _ _ _ _ _ _ _ HPg Henv2)
             (Permutation_Forall HPg Hlive2) Hcl2 Hcf2).
    - rewrite <- (Permutation_length HPg). exact Hbd2.
    - exact Hfr2.
    - exact ART2.
    - exact MI2.
    - exact STK2.
    - exact FRS2.
    - exact SP2.
    - exact VS2.
    - exact LK2'.
    - exact Hgzf2.
    - exact Hapi'.
    - reflexivity.
    - reflexivity.
    - unfold g', gz_used. cbn. lia.
    - apply Z.le_refl.
    - intros Hq0 gq Eq Hm. inversion Eq; subst gq. exact (Hq0 g eq_refl Hm).
    - exact (vp_errno_frame _ _ _ _ _ _ Hfr2 Hec1). }
  assert (CRre : rt_credit RT Σ - CP + (2 * cr_alloc C PHI0 (cr_of FGz_init) g' + gz_Phi C KC phi g' + KC
                                        + (C + KC) * zlen out) <= rt_credit RT Σ2).
  { change (cr_alloc C PHI0 (cr_of FGz_init) g') with (cr_alloc C PHI0 (cr_of FGz_init) g).
    change (gz_Phi C KC phi g') with (gz_Phi C KC phi g).
    rewrite ECP, (cr_flusho_write C KC phi PHI0 (cr_of FGz_init) g Hmw). unfold cr_flusha. clear - CR2 Hcre. lia. }
  exact (vp_from_re CP Σ Σ2 c s st1 m m2 lo g g' fmt args slots out Fm VA (fun _ => True) (cfg_model cf1) cf1 ra sp gp
           tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz VP_RE) v0 v1 v2 b0 b1 b2 b3 b4 b5 b6 b7 s4 s5 s6 s7 s10 s11
           v3 v4 v5 v6 FF2 fc2 fdfs_only_true mat_stable_true Henv HART Hcall Hlo Hsp Hceil Hfk Hcr Hroom Hfmt Hva Hpl
           Hlit HBs Hgv Hsh Hol HW2 CRre ltac:(clear - Hlvr LV2 Hlvs; lia) ltac:(clear - LV2 Hlvs; lia) Hfc2
           (asta_pin RT Σ2 _ _ cf1 HC2')).
Qed.

End GzvprintfS.
