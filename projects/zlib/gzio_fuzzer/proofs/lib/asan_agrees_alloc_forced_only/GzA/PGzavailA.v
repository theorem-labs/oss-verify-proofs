(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzR Require Import GzReadContracts GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import ImplMA GzContractsA GzReadContractsA GzReadCallsA GzKeepA GzReadKitA
  WalkA KitA GzErrno14A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import GzLibContractsA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.


Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Definition GAV : Z := 0xa5c80.
Definition GAV_RD : Z := 0xa5ea8.

(** gz_avail's frame from its sp (176 bytes at 1.4): slot 0, the spills at 8 (a check's bound), 16, 24, 32, 40, 48,
    56, 64, then s11 down to s0 and ra. *)
Definition gav_frame (j : list byte) (b8 b16 b24 b32 b40 b48 b56 b64 : word)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra : word) : list cell :=
  [CB 8 j; C8 b8; C8 b16; C8 b24; C8 b32; C8 b40; C8 b48; C8 b56; C8 b64; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6;
   C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** The return of gz_avail with result [r] and the memory fact [P]: callee-saved registers back. *)
Definition gav_ret (r usp : Z) (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (P : mem -> Prop) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 (m' : mem),
    ms' = MS (mkR ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ P m'.

(* ------------------------------------------------------------------------- *)
(* ------------------------------------------------------------------------- *)

(** Cells side by side, and apart (at [asegs]). *)
Lemma gav_rw_cells_app : forall (m : mem) A cs1 cs2,
  rw_cells asegs m A cs1 -> rw_cells asegs m (A + Z.of_nat (cells_size cs1)) cs2 -> rw_cells asegs m A (cs1 ++ cs2).
Proof.
  intros m A cs1 cs2 [[W1 B1] (HA1 & HN1 & HW1)] [[W2 B2] (HA2 & HN2 & HW2)].
  pose proof (cells_bytes_length cs1 W1) as L1.
  unfold rw_cells, cells_at. rewrite cells_wf_app, cells_bytes_app, cells_size_app, bytes_at_app.
  split; [split; [split; assumption|] |].
  - split; [exact B1|]. rewrite L1. exact B2.
  - split; [lia|]. split; [lia|]. intros i Hi. destruct (Z_lt_dec i (Z.of_nat (cells_size cs1))).
    + apply HW1. lia.
    + replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply HW2. lia.
Qed.

Lemma gav_rw_cells_split : forall (m : mem) A cs1 cs2, rw_cells asegs m A (cs1 ++ cs2) ->
  rw_cells asegs m A cs1 /\ rw_cells asegs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2 [[W B] (HA & HN & HW)].
  apply cells_wf_app in W. destruct W as [W1 W2].
  rewrite cells_bytes_app in B. apply bytes_at_app in B. destruct B as [B1 B2].
  rewrite (cells_bytes_length cs1 W1) in B2.
  rewrite cells_size_app, Nat2Z.inj_add in HN, HW.
  pose proof (Zle_0_nat (cells_size cs1)) as P1. pose proof (Zle_0_nat (cells_size cs2)) as P2.
  split.
  - split; [split; [exact W1| exact B1]|]. split; [exact HA|]. split; [lia|]. intros i Hi. apply HW. lia.
  - split; [split; [exact W2| exact B2]|]. split; [lia|]. split; [lia|]. intros i Hi.
    replace (A + Z.of_nat (cells_size cs1) + i) with (A + (Z.of_nat (cells_size cs1) + i)) by lia. apply HW. lia.
Qed.

(** The z_stream head's next_out / avail_out words (plain GzR/PAvail's [pa_zs_outP] at [asegs]). *)
Lemma gav_zs_out : forall (m : mem) S ni ai ti no ao to (p1 p2 : list byte),
  rw_cells asegs m S (zs_head ni ai ti no ao to p1 p2) -> rw_cells asegs m (S + 24) [C8 (wz no); C4 (wz ao)].
Proof.
  intros m S ni ai ti no ao to p1 p2 H. unfold zs_head in H.
  change [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti); C8 (wz no); C4 (wz ao); CB 4 p2; C8 (wz to)]
    with ([C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti)] ++ [C8 (wz no); C4 (wz ao)] ++ [CB 4 p2; C8 (wz to)]) in H.
  apply gav_rw_cells_split in H. destruct H as [_ H]. apply gav_rw_cells_split in H. destruct H as [H2 _].
  change (Z.of_nat (cells_size [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti)])) with 24 in H2. exact H2.
Qed.

(** The z_stream head with next_out / avail_out as their own cells hold them (plain GzR/PDecomp's [pd_zs_fix] at
    [asegs]). *)
Lemma gav_zs_fix : forall (m : mem) S ni ai ti no ao to (p1 p2 : list byte) no' ao',
  rw_cells asegs m S (zs_head ni ai ti no ao to p1 p2) -> rw_cells asegs m (S + 24) [C8 (wz no'); C4 (wz ao')] ->
  rw_cells asegs m S (zs_head ni ai ti no' ao' to p1 p2).
Proof.
  intros m S ni ai ti no ao to p1 p2 no' ao' H Hc. unfold zs_head in *.
  change [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti); C8 (wz no); C4 (wz ao); CB 4 p2; C8 (wz to)]
    with ([C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti)] ++ [C8 (wz no); C4 (wz ao)] ++ [CB 4 p2; C8 (wz to)]) in H.
  apply gav_rw_cells_split in H. destruct H as [H1 H]. apply gav_rw_cells_split in H. destruct H as [_ H3].
  change (Z.of_nat (cells_size [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti)])) with 24 in H3.
  change (Z.of_nat (cells_size [C8 (wz no); C4 (wz ao)])) with 12 in H3.
  change [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti); C8 (wz no'); C4 (wz ao'); CB 4 p2; C8 (wz to)]
    with ([C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti)] ++ [C8 (wz no'); C4 (wz ao')] ++ [CB 4 p2; C8 (wz to)]).
  apply gav_rw_cells_app; [exact H1|].
  change (Z.of_nat (cells_size [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti)])) with 24.
  apply gav_rw_cells_app; [exact Hc|].
  change (Z.of_nat (cells_size [C8 (wz no'); C4 (wz ao')])) with 12. exact H3.
Qed.

Section StmtD.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable gfuel : nat.
Variables (pc_of stack_of : gz_fn -> Z).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable rd_eof : St -> Z -> Prop.
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable fk_of : gz_fn -> nat.

(** gz_avail as gz_decomp calls it, on the ASan side at a budget [cr], [lv] (plain
    [GzR.GzReadContracts.gz_avail_stmtD]'s text in the A call form; an ADDED statement, [gz_avail_stmtA] is as it
    was and follows from this one): gz_decomp has set next_out / avail_out, and gz_avail writes neither, nor [out],
    s_nout, s_aout or how.  [gz_avail_stmtA]'s text with those two words in the pre and kept in the post, plus
    [avail_keepP] (a 0 comes at the end of the file).  For a read handle the relation pins these two cells
    nowhere, so gz_decomp's tail (x.have = had - avail_out) needs them from here. *)
Definition gz_avail_stmtAD (cr : Z) (lv : nat) : Prop :=
  forall (g : G) (file no ao : Z),
  g_size g <> 0 ->
  call_contract_A addr env frame cl_live cl_frames RT nstep (pc_of FGz_avail) (stack_of FGz_avail) (fk_of FGz_avail)
    cr lv (GzContracts.owned dblocks iblocks (Some g)) (gz_avail gops gfuel g) ERRNO_IV []
    (fun r => GzContracts.owned dblocks iblocks (Some (fst r)))
    (fun _ s m _ a0 _ _ _ _ _ _ _ =>
       GzReadContracts.rd_live asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof g file s m a0
       /\ rw_cells asegs m (file + GZ_OFF_STRM + 24) [C8 (wz no); C4 (wz ao)] /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r s' m' a0' =>
       GzReadContracts.rd_pos asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof g file r s' m' a0'
       /\ avail_keepP g r /\ rw_cells asegs m' (file + GZ_OFF_STRM + 24) [C8 (wz no); C4 (wz ao)]
       /\ errno_cellA m').
End StmtD.

(** The read's count: [subw s4, s4, s11] of [subw size, avail_in] with [avail_in = 0] and [s11 = 0]. *)
Lemma gav_cnt : forall size : Z, 0 <= size < 2 ^ 31 ->
  bv_swrap 32 (bv_swrap 32 (size - bv_unsigned (zx32 (wz 0))) mod 18446744073709551616 - 0) = size.
Proof.
  intros size H. change (bv_unsigned (zx32 (wz 0))) with 0. unfold bv_swrap, bv_wrap.
  change (bv_half_modulus 32) with 2147483648. change (bv_modulus 32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.

(** 1.4: errno's cell (tp - 164 at [tp = TP_A]) is client static data, its shadow byte is 0. *)
Lemma errA_static : forall x, 6300528 <= x < 6300536 -> client_static x.
Proof.
  intros x Hx. split.
  - exists 0x601ad0, 0x623cf8. split; [do 3 right; left; reflexivity| lia].
  - intros (lo & hi & Hin & Hlh). unfold RT_STATIC in Hin.
    repeat (destruct Hin as [E|Hin]; [injection E as <- <-; lia|]). destruct Hin.
Qed.

Lemma shz_err : forall (RT : rt_sig), art_facts RT -> forall (Σ : rts RT) (m : mem) (E : Z) (a : word),
  ART RT Σ m -> E = 6300532 -> a = wz (Z.shiftr E 3 + SHB) -> ov_read_bytes asegs m a 1 = Some [Z_to_bv 8 0].
Proof.
  intros RT AF Σ m E a HA -> Ha.
  assert (AC : acc asegs m 6300528 8).
  { apply (af_acc_static RT AF Σ m 6300528 8 HA); [lia|]. intros i Hi. split; [apply errA_static; lia| lia]. }
  pose proof (zsh_of_acc m 6300528 1 ltac:(reflexivity) ltac:(lia) ltac:(lia) AC) as ZS.
  exact (shz_rdS asegs m 6300528 1 6300532 a ZS ltac:(reflexivity) ltac:(lia) ltac:(cbn; lia) Ha).
Qed.

Lemma shz_err2 : forall (RT : rt_sig), art_facts RT -> forall (Σ : rts RT) (m : mem),
  ART RT Σ m -> ov_read_bytes asegs m (wz (787566 + SHB)) 1 = Some [Z_to_bv 8 0].
Proof.
  intros RT AF Σ m HA. apply (shz_err RT AF Σ m 6300532 _ HA eq_refl). reflexivity.
Qed.

Local Ltac solve_load_err :=
  match goal with
  | |- context [ov_read_bytes asegs ?m (Z_to_bv 64 (787566 + SHB)) 1] =>
      first
      [ match goal with
        | AF : art_facts ?RT, AM : forall m', munch ?W ?m0 m' -> wmono asegs ?m0 m' -> ART ?RT ?Σ m', MU : munch ?W ?m0 m, WM : wmono asegs ?m0 m |- _ =>
            rewrite (shz_err2 RT AF Σ m (AM m MU WM))
        | AF : art_facts ?RT, HA : ART ?RT ?Σ m |- _ =>
            rewrite (shz_err2 RT AF Σ m HA)
        end ]
  end; fold_lit_load; load_post.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | solve_load_err ].

Lemma gav_cnt2 : forall size : Z, 0 <= size < 2 ^ 31 -> bv_swrap 32 (size - bv_unsigned (zx32 (wz 0))) = size.
Proof.
  intros size H. change (bv_unsigned (zx32 (wz 0))) with 0. unfold bv_swrap, bv_wrap.
  change (bv_half_modulus 32) with 2147483648. change (bv_modulus 32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.

Section Walks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (A : Z) (have nxt pos mode fd path size want inp outp direct how start past level strategy reset skip seek msg : Z).
Variables (pad0 pad1 : list byte) (ni ti no ao to : Z) (zp1 zp2 : list byte).

Local Notation head eof err :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek err msg
           pad0 pad1).
Local Notation head0 eof err :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek err msg
           (pad0_ag 0 pad0) pad1).
Local Notation zpub ni' := (zs_head ni' 0 ti no ao to zp1 zp2).

Hypothesis HA0 : 0 < A.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAh : A + 248 < 2 ^ 47.

(** A serious error: -1. *)
Lemma gav_wfatal : forall (Σ : rts RT) (usp lo eof err : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk asegs m lo usp -> lo <= usp - 176 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  client_consts m -> rw_cells asegs m A (head eof err) ->
  err <> 0 -> err <> -5 -> - 2 ^ 31 <= err < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (gav_ret (-1) usp ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (fun m' => munch [(usp - 176, usp)] m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo usp))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc GAV m).
Proof using HAh HA8 HA0 AF.
  intros until m. intros HA LOW IN ST LO SPH LOS HAlo CC GH He1 He2 Her MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GAV, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gz_head in GH.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 176, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 176, usp)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 176%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 176 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 14 lstep.
  do 9 zstep. first [if_lit | br K0].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K1;
    [first [apply mod64_int_eq_l in K1; [exfalso; lia | lia | lia]
           | exfalso; apply He1; clear - K1 Her; Z.div_mod_to_equations; lia] |].
  zstep. zstep. brf K2; [| exfalso; apply He2; clear - K2 Her; Z.div_mod_to_equations; lia].
  zstep. zstep.
  do 15 zstep. release_frame FR ST usp.
  apply evt_done. unfold gav_ret. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 176) with (usp + -176) by lia; exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
Qed.

(** [eof] set: 0. *)
Lemma gav_weof : forall (Σ : rts RT) (usp lo eof err : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk asegs m lo usp -> lo <= usp - 176 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  client_consts m -> rw_cells asegs m A (head eof err) ->
  (err = 0 \/ err = -5) -> eof <> 0 -> - 2 ^ 31 <= eof < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (gav_ret 0 usp ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (fun m' => munch [(usp - 176, usp)] m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo usp))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc GAV m).
Proof using HAh HA8 HA0 AF.
  intros until m. intros HA LOW IN ST LO SPH LOS HAlo CC GH Herr He Her MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GAV, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gz_head in GH.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 176, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 176, usp)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 176%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 176 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 14 lstep.
  do 9 zstep. first [if_lit | br K0].
  zstep. destruct Herr as [-> | ->]; zstep; first [if_lit | br K1].
  2: (zstep; zstep; first [if_lit | br K2]).
  all: do 5 zstep.
  all: first [if_lit | br K3].
  all: zstep.
  all: rewrite sx32_wz by lia.
  all: zstep.
  all: brf K4;
    [first [apply mod64_int_eq_l in K4; [exfalso; lia | lia | lia]
           | exfalso; apply He; clear - K4 Her; Z.div_mod_to_equations; lia] |].
  all: zstep; zstep.
  all: do 15 zstep.
  all: release_frame FR ST usp.
  all: apply evt_done; unfold gav_ret; do 15 eexists; split; [reflexivity|].
  all: split; [replace (usp - 176) with (usp + -176) by lia; exact MU|]; split; [exact WM|]; split; [exact MI| exact ST].
Qed.

(** gz_load's first read: the frame pushed, seven addresses spilled, [again] and errno cleared, to
    read(fd, in, size) through the read interceptor, its return at [GAV_RD]. *)
Lemma gav_wtoread : forall (Σ : rts RT) (usp lo err : Z) (ev : word)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk asegs m lo usp -> lo <= usp - 176 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  client_consts m -> rw_cells asegs m A (head 0 err) -> rw_cells asegs m (A + 136) (zpub ni) ->
  tp = wz TP_A -> rw_cells asegs m (TP_A + -164) [C4 ev] -> TP_A + -160 <= lo ->
  (TP_A + -160 <= A \/ A + 248 <= TP_A + -164) ->
  (err = 0 \/ err = -5) -> 0 < size < 2 ^ 30 -> 0 <= fd < 2 ^ 31 -> 0 < inp < 2 ^ 47 -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (m' : mem) (t0' t1' t2' a3' a4' a5' a6' a7' s1' s2' s5' s6' s7' s8' s10'
                                t3' t4' t5' t6' b8 : word) (j : list byte),
      ms' = MS (mkR (wz GAV_RD) (wz (usp + -176)) gp tp t0' t1' t2' (wz A) s1' (wz fd) (wz inp) (wz size)
                    a3' a4' a5' a6' a7' s2' (wz 0) (wz (A + 88)) s5' s6' s7' s8' (wz SHB) s10'
                    (wz ((A + 88) ≫ 3 + SHB)) t3' t4' t5' t6')
               F (wz e_read) fc None m' (seg_rom asegs)
      /\ rw_cells asegs m' (usp + -176)
           (gav_frame j b8 (wz ((A + 76) ≫ 3 + SHB)) (wz ((A + 48) ≫ 3 + SHB)) (wz ((A + 144) ≫ 3 + SHB))
                      (wz ((A + 136) ≫ 3)) (wz (A + 136)) (wz (A + 48)) (wz (A + 144))
                      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)
      /\ stk asegs m' lo (usp + -176)
      /\ rw_cells asegs m' A (head0 0 err) /\ rw_cells asegs m' (A + 136) (zpub ni)
      /\ rw_cells asegs m' (TP_A + -164) [C4 (wz 0)]
      /\ munch [(usp - 176, usp); (A, A + 136); (TP_A + -164, TP_A + -160)] m m' /\ wmono asegs m m' /\ mem_inv asegs m')
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc GAV m).
Proof using HAh HA8 HA0 AF.
  intros until m. intros HA LOW IN ST LO SPH LOS HAlo CC GH ZP ETP ER TP2 TP3 Herr Hsz Hfd Hinp MI.
  destruct CC as (G1 & G2 & _ & _).
  assert (L12 : (12 <= length pad0)%nat) by (eapply gz_head_pad0_len; exact GH).
  subst tp. unfold TP_A in *. change (6300696 + -164) with 6300532 in *. change (6300696 + -160) with 6300536 in *.
  unfold entry_st, GAV, GAV_RD, e_read, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gz_head in GH. unfold zs_head in ZP.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 176, usp); (A, A + 136); (6300532, 6300536)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 176, usp); (A, A + 136); (6300532, 6300536)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia |];
        apply wclient_cons; [intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia] |];
        apply wclient_cons; [intros x Hx; right; left; apply errA_static; lia | apply wclient_nil]).
  carve_frame 176%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 176 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 14 lstep.
  do 9 zstep. first [if_lit | br K0].
  zstep. destruct Herr as [-> | ->]; zstep; first [if_lit | br K1].
  2: (zstep; zstep; first [if_lit | br K2]).
  (* eof = 0 *)
  all: do 5 zstep.
  all: first [if_lit | br K3].
  all: zstep.
  all: zstep.
  all: first [if_lit | br K4].
  (* avail_in = 0 *)
  all: do 5 zstep.
  all: first [if_lit | br K5].
  all: zstep.
  all: do 4 zstep.
  all: first [if_lit | br K6].
  all: do 4 zstep.
  all: first [if_lit | br K7].
  all: do 3 zstep.
  all: first [if_lit | br K8].
  all: do 6 zstep.
  all: first [if_lit | br K9].
  all: do 3 zstep.
  all: lstep.
  all: do 3 zstep.
  all: first [if_lit | br K10].
  all: do 6 lstep.
  all: lstep.
  all: do 4 zstep.
  all: do 5 zstep.
  all: first [if_lit | br K11].
  all: do 3 zstep.
  all: lstep.
  all: do 5 zstep.
  all: lstep.
  all: do 3 zstep.
  all: brf K12.
  2,4: (exfalso; try rewrite sx32_wz in K12 by lia; try change (bv_unsigned (zx32 (wz 0))) with 0 in K12; unfold bv_swrap, bv_wrap in K12;
        try change (bv_half_modulus 32) with 2147483648 in K12; try change (bv_modulus 32) with 4294967296 in K12;
        try rewrite unsigned_lit in K12 by lia; clear - K12 Hsz; Z.div_mod_to_equations; lia).
  all: do 2 zstep.
  all: first [if_lit | br K13].
  all: zstep.
  all: try rewrite sx32_wz by lia.
  all: do 4 zstep.
  all: try rewrite !sx32_wz by lia.
  all: try rewrite gav_cnt by lia.
  all: try rewrite gav_cnt2 by lia.
  all: apply evt_done; do 22 eexists; split; [reflexivity|].
  all: split; [unfold gav_frame; exact FR|]; split; [exact ST|].
  all: split; [apply head_again_set; [exact L12| exact GH]|]; split; [exact ZP|]; split; [eassumption|].
  all: split; [exact MU|]; split; [exact WM| exact MI].
Qed.

(** read returned 0: [eof = 1], [avail_in] stays 0, [next_in = in]; the saved registers back, 0. *)
Lemma gav_wafter : forall (Σ : rts RT) (usp lo err : Z) (j : list byte) (b8 : word)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1 s2 s5 s6 s7 s8 s10
     t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -176)
    (gav_frame j b8 (wz ((A + 76) ≫ 3 + SHB)) (wz ((A + 48) ≫ 3 + SHB)) (wz ((A + 144) ≫ 3 + SHB))
               (wz ((A + 136) ≫ 3)) (wz (A + 136)) (wz (A + 48)) (wz (A + 144))
               cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk asegs m lo (usp + -176) -> lo <= usp - 176 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells asegs m A (head0 0 err) -> rw_cells asegs m (A + 136) (zpub ni) -> 0 < inp < 2 ^ 47 -> mem_inv asegs m ->
  evt asegs (gav_ret 0 usp cra gp tp cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 F fc
               (fun m' => munch [(A, A + 184)] m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo usp
                          /\ rw_cells asegs m' A (head0 1 err) /\ rw_cells asegs m' (A + 136) (zpub inp)))
    (MS (mkR (wz GAV_RD) (wz (usp + -176)) gp tp t0 t1 t2 (wz A) s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 (wz 0)
             (wz (A + 88)) s5 s6 s7 s8 (wz SHB) s10 (wz ((A + 88) ≫ 3 + SHB)) t3 t4 t5 t6)
        F (wz GAV_RD) fc None m (seg_rom asegs)).
Proof using HA8 HA0 AF.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo GH ZP Hinp MI.
  unfold GAV_RD, gav_frame in *. unfold gz_head in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(A, A + 184)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 184)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  zstep. zstep. first [if_lit | br K0].
  zstep. first [if_lit | br K1].
  zstep. zstep. first [if_lit | br K2].
  zstep. ls.
  zstep. zstep. zstep. first [if_lit | br K3].
  zstep. zstep. zstep. ls.
  zstep. zstep. zstep. zstep. first [if_lit | br K4].
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K5].
  zstep. ls.
  do 15 zstep. release_frame FR ST usp.
  apply evt_done. unfold gav_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST|].
  split; [exact GH| exact ZP].
Qed.

End Walks.

Section Main.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variables (pc_of stack_of : gz_fn -> Z).
Hypothesis Hpc : pc_of FGz_avail = GAV.
Variable read_stack : Z.
(* gz_avail's frame is 176 (add sp,sp,-176 at 0xa5ce0). *)
Hypothesis Hstk : 176 + RT_STACK <= stack_of FGz_avail /\ 176 + read_stack <= stack_of FGz_avail.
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
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Hypothesis Hcr0 : 0 <= cr_of FGz_avail.
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).
Hypothesis Hheap : law_heap_below addr env.
Hypothesis READA : read_eof_specA gops read_stack addr env frame cl_live cl_frames RT nstep rd_eof.
(** gz_load clears errno before its read (__errno_location at 0xa5e9c, a
    3-instruction leaf the walk steps through: [tp - 164]; then [sw zero] there), so the two errno laws of
    GzA.GzErrno14A (GzP.GzErrno14's at [asegs]), proved once by the instance.  The other new calls are unreachable
    under this Section: strerror (0xa5ffc) and gz_error(Z_ERRNO) (0xa600c) follow a failed read, and
    [read_eof_specA]'s read returns 0. *)
Hypothesis law_errno_cellA : errno_cell_lawA addr env.
Hypothesis law_errnoA : errno_write_lawA addr env frame.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzh := (gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(* ------------------------------------------------------------------------- *)
(* The model on the paths                                                    *)
(* ------------------------------------------------------------------------- *)

(** The handle after a read at end of file: eof set, next_in = in, avail_in = 0 (GzR.PAvail's [pa_after]). *)
Definition gav_after (g : G) : G := set_src (SrcIn 0) (set_ain 0 (set_eof 1 (set_again 0 g))).

Lemma gav_after_eq : forall g : G,
  set_src (SrcIn 0) (set_ain (0 + zlen (@nil Z)) (set_inb (lput (b_data (g_in (set_eof 1 (set_again 0 g)))) 0 [])
    (set_eof 1 (set_again 0 g))))
  = gav_after g.
Proof using.
  intros g. destruct g as [self x mode fd path size want [bp bd] out direct junk how again start eof past level strategy
                           reset skip seek err msg strm].
  reflexivity.
Qed.

Lemma gav_model_fatal : forall (g : G) s Q c,
  g_err g <> Z_OK -> g_err g <> Z_BUF_ERROR -> implMA asegs node nstep obsF (mret (g, -1)) s Q c ->
  implMA asegs node nstep obsF (gz_avail gops gfuel g) s Q c.
Proof using gret_mret.
  intros g s Q c H1 H2 H. unfold gz_avail.
  destruct (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) eqn:E1.
  - rewrite gret_mret. exact H.
  - exfalso. apply negb_false_iff in E1. apply orb_true_iff in E1.
    destruct E1 as [E|E]; apply Z.eqb_eq in E; contradiction.
Qed.

Lemma gav_model_eof : forall (g : G) s Q c,
  (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) -> g_eof g <> 0 -> implMA asegs node nstep obsF (mret (g, 0)) s Q c ->
  implMA asegs node nstep obsF (gz_avail gops gfuel g) s Q c.
Proof using gret_mret.
  intros g s Q c He H0 H. unfold gz_avail.
  destruct (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) eqn:E1.
  { exfalso. destruct He as [He|He]; rewrite He in E1; cbv in E1; discriminate E1. }
  destruct (negb (g_eof g =? 0)) eqn:E2.
  - rewrite gret_mret. exact H.
  - exfalso. apply negb_false_iff in E2. apply Z.eqb_eq in E2. contradiction.
Qed.

Lemma gav_model_unr : forall (g : G) s Q c,
  gfuel = O -> (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) -> g_eof g = 0 ->
  implMA asegs node nstep obsF (gz_avail gops gfuel g) s Q c.
Proof using Hnobs gunr_munr gbind_mbind.
  intros g s Q c Ef He Eeof. unfold gz_avail.
  destruct (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) eqn:E1.
  { exfalso. destruct He as [He|He]; rewrite He in E1; cbv in E1; discriminate E1. }
  destruct (negb (g_eof g =? 0)) eqn:E2.
  { exfalso. rewrite Eeof in E2. cbv in E2. discriminate E2. }
  cbv zeta. unfold gz_load. rewrite Ef. cbn [gz_load_loop].
  rewrite gbind_mbind, gunr_munr. apply (implMA_bindK nstep Hnobs). apply implMA_unr.
Qed.

(** The read path: read(fd, in, size) returns 0; the handle is [gav_after g], the result 0. *)
Lemma gav_model_read : forall (g : G) n s (Q : G * Z -> St -> config -> Prop) c,
  gfuel = S n -> (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) -> g_eof g = 0 -> s_ain (g_strm g) = 0 ->
  0 < g_size g < 2 ^ 30 ->
  implMA asegs node nstep obsF (gsys_read gops (g_fd g) (g_size g)) s
    (fun a s' c' => a = (0, []) /\ implMA asegs node nstep obsF (mret (gav_after g, 0)) s' Q c') c ->
  implMA asegs node nstep obsF (gz_avail gops gfuel g) s Q c.
Proof using Hnobs gbind_mbind gret_mret.
  intros g n s Q c Ef He Eeof Eain Hsz H. unfold gz_avail.
  destruct (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) eqn:E1.
  { exfalso. destruct He as [He|He]; rewrite He in E1; cbv in E1; discriminate E1. }
  destruct (negb (g_eof g =? 0)) eqn:E2.
  { exfalso. rewrite Eeof in E2. cbv in E2. discriminate E2. }
  cbv zeta. rewrite Eain. replace (negb (0 =? 0)) with false by reflexivity. cbv beta iota.
  unfold gz_load. rewrite Ef. cbn [gz_load_loop].
  match goal with |- context [Z.min ?a ?b] =>
    replace (Z.min a b) with (g_size g) by (unfold GZ_MAXPUT, zlen; cbn [length Z.of_nat]; lia) end.
  unfold c_read.
  rewrite gbind_mbind. rewrite gbind_mbind. rewrite gbind_mbind.
  apply (implMA_bindK nstep Hnobs). apply (implMA_bindK nstep Hnobs). apply (implMA_bindK nstep Hnobs).
  eapply implMA_mono; [exact H|]. intros a s' c' [-> Hk].
  cbv beta iota. replace (sys_failed 0) with false by reflexivity. cbv beta iota.
  rewrite gret_mret. apply (implMA_retF nstep). cbv beta iota.
  rewrite gret_mret. apply (implMA_retF nstep). cbv beta iota.
  replace (0 =? -1) with false by reflexivity. cbv beta iota.
  rewrite gret_mret. rewrite gav_after_eq. exact Hk.
Qed.

(* ------------------------------------------------------------------------- *)
(* The handle after the read (GzR.PAvail's lemmas)                           *)
(* ------------------------------------------------------------------------- *)

Lemma gav_er_after : forall g : G, gz_er (Some g) -> g_mode g = GZ_READ -> gz_er (Some (gav_after g)).
Proof using.
  intros g H Hm g0 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16).
  exact (conj H1 (conj H2 (conj eq_refl (conj (or_intror eq_refl) (conj H5 (conj H6 (conj H7 (conj H8
           (conj H9 (conj H10 (conj H11 (conj H12 (conj H13 (conj H14
           (conj (fun E => conj eq_refl (proj2 (H15 E))) eq_refl))))))))))))))).
Qed.

Lemma gav_ok_after : forall g : G, gz_ok g -> gz_ok (gav_after g).
Proof using.
  intros g (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 &
            H20 & H21 & H22 & H23 & H24 & Htl).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj _
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj _ (conj H20 (conj H21
         (conj H22 (conj H23 (conj H24 _)))))))))))))))))))))))); cbn; try unfold in_int in *; lia.
Qed.

Lemma gav_fields_after : forall (g : G) inp outp nxt start skip ni ni' no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  gz_fields addr (gav_after g) inp outp nxt start skip ni' no how 1 past rst ao.
Proof using.
  intros g inp outp nxt start skip ni ni' no how eof past rst ao (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9) Hm.
  refine (conj H1 (conj H2 (conj H3 (conj _ (conj H5 (conj H6 (conj _ (conj H8 _)))))))).
  - intros _. destruct (H4 Hm) as (E1 & E2 & _ & E4). exact (conj E1 (conj E2 (conj eq_refl E4))).
  - intros Hc. exfalso. apply Hc. reflexivity.
  - intros Hw. exfalso. change (g_mode g = GZ_WRITE) in Hw. rewrite Hm in Hw. unfold GZ_WRITE, GZ_READ in Hw.
    discriminate.
Qed.

Lemma gav_keeps_cells : forall K (m m' : mem) A cs lo hi, rw_cells asegs m A cs -> keeps asegs K m m' ->
  In (lo, hi) K -> lo <= A -> A + Z.of_nat (cells_size cs) <= hi -> rw_cells asegs m' A cs.
Proof using. intros K m m' A cs lo hi Hc Hk Hin H1 H2. exact (rw_cells_keeps K m m' A cs lo hi Hk Hin H1 H2 Hc). Qed.

Lemma gav_stk_sub : forall (m : mem) lo lo' hi, stk asegs m lo hi -> lo <= lo' -> stk asegs m lo' hi.
Proof using. intros m lo lo' hi (H0 & H1 & H) Hl. split; [lia|]. split; [exact H1|]. intros a Ha. apply H. lia. Qed.

Lemma gav_gzm_o : forall m m' (g : G) inp outp nxt start skip ni no how eof past rst ao W,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem asegs addr dblocks iblocks m g inp outp ni -> s_ain (g_strm g) = 0 ->
  munch W m m' -> wmono asegs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (gz_owned dblocks iblocks g)) ->
  gz_mem asegs addr dblocks iblocks m' g inp outp ni.
Proof using.
  intros m m' g inp outp nxt start skip ni no how eof past rst ao W Hf Hmem Ea Hmu Hwm HW.
  rewrite Forall_forall in HW.
  assert (Hown : forall p n bs, In (addr p, addr p + n) (fp_of addr (gz_owned dblocks iblocks g)) ->
            n = Z.of_nat (length bs) ->
            u8arr asegs m (addr p) (gz_bytes bs) -> u8arr asegs m' (addr p) (gz_bytes bs)).
  { intros p n bs Hin En [Hb Hw]. pose proof (HW _ Hin) as D. cbn [fst snd] in D. split.
    - eapply bytes_at_transport; [exact Hb| exact Hmu|]. unfold gz_bytes. rewrite length_map.
      replace (Z.of_nat (length bs)) with (addr p + n - addr p) by lia. exact D.
    - eapply wr_at_transport; [exact Hw| exact Hwm]. }
  destruct Hmem as (Hin & Hout & Huser & Hpath & Hmsg). destruct Hf as (Hfi & Hfo & _).
  split; [|split; [|split; [|split]]].
  - intros Hs. destruct (Hfi Hs) as (p & Ep & ->).
    apply (Hown p (zlen (b_data (g_in g)))); [| unfold zlen; reflexivity| apply Hin; exact Hs].
    apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen (b_data (g_in g)))). apply in_owned_in; [exact Hs| exact Ep].
  - intros Hol. destruct (Hfo Hol) as (p & Ep & ->).
    apply (Hown p (zlen (b_data (g_out g)))); [| unfold zlen; reflexivity| apply Hout; exact Hol].
    apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen (b_data (g_out g)))).
    apply in_owned_out; [exact (proj1 Hol)| exact Ep].
  - rewrite Ea. intros Hc. exfalso. apply Hc. reflexivity.
  - apply (Hown (fst (g_path g)) (zlen (snd (g_path g)) + 1)); [| rewrite <- zlen_app1; reflexivity| exact Hpath].
    apply (in_fp addr (gz_owned dblocks iblocks g) (fst (g_path g), zlen (snd (g_path g)) + 1)). apply in_owned_path.
  - intros p bs Em. apply (Hown p (zlen bs + 1)); [| rewrite <- zlen_app1; reflexivity| apply (Hmsg p bs Em)].
    apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen bs + 1)). apply (in_owned_msg dblocks iblocks g p bs Em).
Qed.

Lemma gav_gzz_o : forall m m' (g : G) ti to W,
  gz_zstate asegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  munch W m m' -> wmono asegs m m' ->
  disjoint_from W (addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (gz_owned dblocks iblocks g)) ->
  gz_zstate asegs zrd zri d_tin d_tout i_tin i_tout m' (addr (g_self g) + GZ_OFF_STRM) g ti to.
Proof using zrd_frame zri_frame.
  intros m m' g ti to W Hz Hmu Hwm Hpriv HW. rewrite Forall_forall in HW.
  unfold gz_zstate in Hz |- *.
  assert (Hz_sep : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g)) ->
            Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr l)).
  { intros l Hl. apply Forall_forall. intros iv Hiv. apply HW.
    unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
    apply in_fp. apply in_owned_z. apply Hl. exact Hpn. }
  destruct (s_z (g_strm g)) as [|d|i] eqn:Ezz.
  - destruct Hz as [j Hj]. exists j. eapply rw_cells_transport; [exact Hj| exact Hmu| exact Hwm|].
    cbn [cells_size csize]. unfold ZSTREAM_SIZE, ZSTREAM_PUB in Hpriv. exact Hpriv.
  - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption].
    eapply zrd_frame; [exact Hd| exact Hmu| exact Hwm| exact Hpriv|].
    apply Hz_sep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
  - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
    eapply zri_frame; [exact Hi| exact Hmu| exact Hwm| exact Hpriv|].
    apply Hz_sep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_avail                                                                  *)
(* ------------------------------------------------------------------------- *)

Theorem gz_avail_ok_atD : forall (cr : Z) (lv : nat), 0 <= cr ->
  gz_avail_stmtAD gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
    env frame cl_live cl_frames rd_eof RT nstep fk_of cr lv.
Proof using READA Hheap Halign Hnobs AF zri_frame zrd_frame Hzri Hzrd Hlaws client Hstk read_stack Hpc gunr_munr gbind_mbind gret_mret law_errno_cellA law_errnoA.
  intros cr lv Hcrg.
  unfold gz_avail_stmtAD, call_contract_A. intros g file no ao Hsz.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre _ Hlo Hsp Hfc Hfdo Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as [([Hf Ha0] & Hmd & Her & Hrok) [Hc _]].
  rewrite Hpc in HA.
  (* 1.4: errno's cell at any env of this caller (law_errno_cellA), as errno_cellA *)
  assert (ECA : forall c0 s0' m0 O0 sp0 lo0, env c0 s0' m0 O0 sp0 tp lo0 -> errno_cellA m0).
  { intros c0 s0' m0 O0 sp0 lo0 E0.
    destruct (law_errno_cellA _ _ _ _ _ _ _ E0 ltac:(destruct Henv as (_ & Htp1 & _); exact Htp1)) as ([e0 Er0] & _).
    exists e0. assert (ETP0 : bv_unsigned tp = TP_A).
    { destruct Henv as (_ & Htp0 & _). rewrite Htp0. apply unsigned_lit. unfold TP_A. lia. }
    rewrite ETP0 in Er0. exact Er0. }
  pose proof Hstk as [Hstk1 Hstk2].
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf).
  pose proof Hcall as (ST0 & LOW & LRT & USPH & USP16).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (af_sp0_win RT AF Σ m HART) as SPW. pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hssep.
  set (usp := bv_unsigned sp) in *.
  assert (EUSP : bv_unsigned sp = usp) by reflexivity.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (LOS : 0x7fff7f800000 <= lo) by ul.
  assert (LO144 : lo <= usp - 176) by ul.
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
  (* the frame push's writes: the runtime, the env and the owned blocks after them *)
  assert (AM : forall m', munch [(usp - 176, usp)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HART LOW MU' WM').
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. ul. }
  assert (ENV : forall m', munch [(usp - 176, usp)] m m' -> wmono asegs m m' -> mem_inv asegs m' ->
                  env c s m' (owned (Some g)) sp tp lo /\ frame c s s m m' sp []).
  { intros m' MU' WM' MI'. apply (Lown c s m m' (owned (Some g)) sp tp lo Henv0); [| exact WM'| exact MI'].
    eapply munch_weaken; [| exact MU']. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  assert (KEEP : forall m', munch [(usp - 176, usp)] m m' -> wmono asegs m m' ->
                   keeps asegs (fp_of addr (owned (Some g))) m m').
  { intros m' MU' WM'. apply (disj_all_keeps asegs _ _ m m' MU' WM'). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  (* the handle: its head and stream cells, its block live, 8-aligned and below the stack; the in buffer *)
  pose proof Hf as Hf'. destruct Hf' as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file a0.
  pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
  destruct (Her g eq_refl Hmd) as (Er_how & Er_dir & Er_ain & Er_eof & Er_have & Er_size & Er_want & Er_fd & Er_err &
                                   Er_z0 & Er_z1 & Er_mok & _).
  unfold Z_OK, Z_BUF_ERROR, Z_MEM_ERROR, Z_DATA_ERROR in Er_err.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no0 & ti & to & how & eof & past & rst & ao0 & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs0 & Hfields00 & Hmem & Hz & Hdisj & Hrng).
  (* the D form: next_out / avail_out as the caller's two cells hold them (a read handle pins them nowhere) *)
  pose proof (gav_zs_fix m _ _ _ _ _ _ _ _ _ no ao Hzs0 Hc) as Hzs.
  assert (Hfields : gz_fields addr g inp outp nxt start skip ni no how eof past rst ao).
  { destruct Hfields00 as (Hq1 & Hq2 & Hq3 & Hq4 & Hq5 & Hq6 & Hq7 & _).
    refine (conj Hq1 (conj Hq2 (conj Hq3 (conj Hq4 (conj Hq5 (conj Hq6 (conj Hq7 _))))))).
    try (apply conj); intros Hcw; exfalso; try unfold comp_live in Hcw;
      lazymatch type of Hcw with _ /\ _ => destruct Hcw as (_ & Hcw & _) | _ => idtac end;
      change (g_mode g = GZ_WRITE) in Hcw; rewrite Hmd in Hcw; unfold GZ_READ, GZ_WRITE in Hcw;
      first [discriminate Hcw | (clear - Hcw; lia)]. }
  pose proof Hfields as Hfields0.
  destruct Hfields as (Hfin & Hfout & Hfnxt & Hfrd & Hfrst & Hfskip & Hfni & Hfcomp).
  destruct (Hfrd Hmd) as (Est & Ehw & Eef & Eps).
  rewrite Er_ain in Hzs. unfold GZ_OFF_STRM in Hzs.
  assert (INA : In (addr (g_self g), 248) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof (af_live_range RT AF Σ m _ _ HART INA) as (HAp0 & HAe & _).
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. inversion HHB as [|? ? HAlo _]. cbn [snd] in HAlo.
  unfold GZ_STATE_SIZE in HAlo, Hhi.
  assert (HAh : addr (g_self g) + 248 < 2 ^ 47) by ul.
  pose proof (af_client_consts RT AF Σ m HART) as CC.
  specialize (Hinlen Hsz). rewrite Hmd, Z.eqb_refl in Hinlen.
  destruct (Hfin Hsz) as (pin & Epin & Einp).
  assert (INP : In (addr pin, g_size g) (rt_live RT Σ)).
  { rewrite Forall_forall in Hlive. replace (g_size g) with (zlen (b_data (g_in g))) by lia.
    exact (Hlive (pin, zlen (b_data (g_in g))) (or_intror (in_owned_in dblocks iblocks g pin Hsz Epin))). }
  pose proof (af_live_range RT AF Σ m _ _ HART INP) as (Hpin0 & Hpine & _).
  assert (Hinp : 0 < inp < 2 ^ 47) by (rewrite Einp; ul).
  assert (Hcase : (g_err g = 0 \/ g_err g = -5) \/ (g_err g <> 0 /\ g_err g <> -5)) by lia.
  destruct Hcase as [Eob|[Nerr Nerr5]].
  2:{ (* a serious error: -1 *)
    apply gav_model_fatal; [unfold Z_OK; exact Nerr| unfold Z_BUF_ERROR; exact Nerr5|].
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
    { intros ms <-.
      exact (gav_wfatal RT AF (addr (g_self g)) (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g)
               (addr (fst (g_path g))) (g_size g) (g_want g) inp outp (g_direct g) how start past (g_level g)
               (g_strategy g) rst skip (g_seek g) (msg_addr addr g) (pad0_14 g pad0) pad1 HAp0 HA8 HAh Σ usp lo eof (g_err g)
               ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
               HART LOW INA ST0 LO144 USPH LOS HAlo CC Hhead Nerr Nerr5 ltac:(lia) MI). }
    intros c' HA'. exists Σ. split; [| split; [reflexivity| split; [lia| split; [reflexivity| split; [reflexivity| split; [lia|
      exact (live_keep_refl _ _ _)]]]]]].
    destruct (asta_unpin RT Σ PMc mo0 _ c' HA') as [HA'' _].
    apply (asta_mono RT Σ (fun _ => True) _ _ c' (asta_true RT Σ PMc _ c' HA'')).
    intros ms (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU' & WM' & MI' & ST').
    destruct (ENV m' MU' WM' MI') as [Henv' Hfr'].
    pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m' _ g Hf
                  (fun Ha => False_ind _ (Ha Er_ain)) (KEEP m' MU' WM')) as Hfm.
    split.
    - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
      split; [split; [exact Henv'| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| exact Hcf]]]]|].
      split; [exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr' (Z.le_refl _) (fun _ _ => I))|]. split; [apply keeps_nil|].
      split; [| split;
        [ unfold avail_keepP; cbn [fst snd]; repeat (split; [reflexivity|]); intros E; discriminate E
        | split; [apply (rw_cells_agree_nw asegs m m' _ _ Hc); intros xq9 Hxq9; apply MU'; cbn [outside]; split; [| exact I];
          cbv beta in Hxq9; change (Z.of_nat (cells_size [C8 (wz no); C4 (wz ao)])) with 12 in Hxq9;
          unfold GZ_OFF_STRM in Hxq9; clear - Hxq9 HAlo LO144; lia| exact (ECA _ _ _ _ _ _ Henv')] ]].
      unfold rd_pos, rd_res, rd_after. cbn [fst snd].
      split; [split; [rewrite gzw_wz; reflexivity| split; [right; reflexivity|
                split; [exact Hmd| split; [exact Hfm| split; [exact Her| exact Hrok]]]]]|].
      split; [exact (same_pos_refl g)|].
      unfold look_res. cbn [fst snd]. split; [intros E; discriminate E| intros _; unfold Z_OK, Z_BUF_ERROR;
        exact (conj Nerr Nerr5)].   (* PRUNE: lia over the whole context ran 78-82 s for this *)
    - cbn [ms_mem]. split; [exact (AM m' MU' WM')| split; [exact MI'| exact ST']]. }
  destruct Er_eof as [E0|E1].
  2:{ (* at end of file already: 0 *)
    apply gav_model_eof; [unfold Z_OK, Z_BUF_ERROR; exact Eob| lia|].
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
    { intros ms <-.
      exact (gav_weof RT AF (addr (g_self g)) (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g)
               (addr (fst (g_path g))) (g_size g) (g_want g) inp outp (g_direct g) how start past (g_level g)
               (g_strategy g) rst skip (g_seek g) (msg_addr addr g) (pad0_14 g pad0) pad1 HAp0 HA8 HAh Σ usp lo eof (g_err g)
               ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
               HART LOW INA ST0 LO144 USPH LOS HAlo CC Hhead Eob ltac:(lia) ltac:(lia) MI). }
    intros c' HA'. exists Σ. split; [| split; [reflexivity| split; [lia| split; [reflexivity| split; [reflexivity| split; [lia|
      exact (live_keep_refl _ _ _)]]]]]].
    destruct (asta_unpin RT Σ PMc mo0 _ c' HA') as [HA'' _].
    apply (asta_mono RT Σ (fun _ => True) _ _ c' (asta_true RT Σ PMc _ c' HA'')).
    intros ms (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU' & WM' & MI' & ST').
    destruct (ENV m' MU' WM' MI') as [Henv' Hfr'].
    pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m' _ g Hf
                  (fun Ha => False_ind _ (Ha Er_ain)) (KEEP m' MU' WM')) as Hfm.
    split.
    - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
      split; [split; [exact Henv'| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| exact Hcf]]]]|].
      split; [exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr' (Z.le_refl _) (fun _ _ => I))|]. split; [apply keeps_nil|].
      split; [| split;
        [ unfold avail_keepP; cbn [fst snd]; repeat (split; [reflexivity|]); intros _; exact E1
        | split; [apply (rw_cells_agree_nw asegs m m' _ _ Hc); intros xq9 Hxq9; apply MU'; cbn [outside]; split; [| exact I];
          cbv beta in Hxq9; change (Z.of_nat (cells_size [C8 (wz no); C4 (wz ao)])) with 12 in Hxq9;
          unfold GZ_OFF_STRM in Hxq9; clear - Hxq9 HAlo LO144; lia| exact (ECA _ _ _ _ _ _ Henv')] ]].
      unfold rd_pos, rd_res, rd_after. cbn [fst snd].
      split; [split; [rewrite gzw_wz; reflexivity| split; [left; reflexivity|
                split; [exact Hmd| split; [exact Hfm| split; [exact Her| exact Hrok]]]]]|].
      split; [exact (same_pos_refl g)|].
      unfold look_res. cbn [fst snd]. split; [intros _; exact Hsz| intros E; discriminate E].
    - cbn [ms_mem]. split; [exact (AM m' MU' WM')| split; [exact MI'| exact ST']]. }
  (* the read: read(fd, in, size) returns 0 *)
  assert (Eeof0 : eof = 0) by lia. clear Eef. subst eof.
  destruct (Nat.eq_dec gfuel 0) as [Egf|Ngf].
  { apply gav_model_unr; [exact Egf| unfold Z_OK, Z_BUF_ERROR; exact Eob| exact E0]. }
  apply (gav_model_read g (Nat.pred gfuel));   (* PRUNE: the two lia's ran 117 s over the whole context *)
    [clear - Ngf; lia| unfold Z_OK, Z_BUF_ERROR; exact Eob| exact E0| exact Er_ain| clear - Hsz Er_size Er_want; lia|].
  assert (ETP : bv_unsigned tp = TP_A) by (rewrite Htp; apply unsigned_lit; unfold TP_A; lia).
  destruct (law_errno_cellA _ _ _ _ _ _ _ Henv0 Htp) as ([ev ER] & TP1 & TP2 & TPO).
  rewrite ETP in ER, TP2, TPO.
  change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in TPO.
  pose proof (proj1 (Forall_forall _ _) TPO _ (in_gzfp_self addr dblocks iblocks g)) as TP3. cbn [fst snd] in TP3.
  unfold GZ_STATE_SIZE in TP3.
  assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
  { intros ms <-.
    exact (gav_wtoread RT AF (addr (g_self g)) (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g)
             (addr (fst (g_path g))) (g_size g) (g_want g) inp outp (g_direct g) how start past (g_level g)
             (g_strategy g) rst skip (g_seek g) (msg_addr addr g) (pad0_14 g pad0) pad1 ni ti no ao to p1 p2 HAp0 HA8 HAh
             Σ usp lo (g_err g) ev
             ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
             HART LOW INA ST0 LO144 USPH LOS HAlo CC Hhead Hzs Htp ER TP2 TP3 Eob
             ltac:(clear - Hsz Er_size Er_want; lia) ltac:(clear - Er_fd Hfd; lia) Hinp MI). }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ _ _ c1 HA1x) as (ms1 & (m1 & rx0 & rx1 & rx2 & x3 & x4 & x5 & x6 & x7 & r1' & r2' & r5' & r6' & r7' & r8' & r10' &
                                                     w4 & w5 & w6 & w7 & b8 & j & -> & FR1 & STK1 & GH1 & ZP1 & ER1 &
                                                     MU1 & WM1 & MI1) & HA1).
  clear HA1x.
  assert (AM1 : forall m', munch [(usp - 176, usp); (addr (g_self g), addr (g_self g) + 136); (TP_A + -164, TP_A + -160)] m m' ->
                   wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HART LOW MU' WM').
    apply wclient_cons; [intros xq9 Hx; left; ul |].
    apply wclient_cons; [intros xq9 Hx; right; right; left; exists (addr (g_self g)), 248; split; [exact INA| lia] |].
    apply wclient_cons; [intros xq9 Hx; right; left; apply errA_static; unfold TP_A in *; lia | apply wclient_nil]. }
  pose proof (AM1 m1 MU1 WM1) as ART1.
  assert (ESP1 : bv_unsigned (wz (usp + -176)) = usp + -176) by (apply unsigned_lit; ul).
  assert (HWo : Forall (fun iv => disjoint_from [(usp - 176, usp); (addr (g_self g), addr (g_self g) + 136);
                                                (TP_A + -164, TP_A + -160)] (fst iv) (snd iv - fst iv))
                       (fp_of addr (gz_owned dblocks iblocks g))).
  { apply Forall_forall. intros iv Hiv.
    pose proof (in_gzfp_owned addr dblocks iblocks g _ Hiv) as Hiv'.
    pose proof (proj1 (Forall_forall _ _) HHB _ Hiv') as B1.
    pose proof (proj1 (Forall_forall _ _) TPO _ Hiv') as B2.
    cbv beta in B1, B2.
    pose proof (owned_sep_hz addr dblocks iblocks g iv Hdisj Hiv) as B3. unfold hz_iv in B3.
    cbn [disjoint_from] in B3 |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in B3. destruct B3 as [B3 _].
    split; [lia| split; [lia| split; [lia| exact I]]]. }
  assert (LOSP : lo <= bv_unsigned (wz (usp + -176)) <= bv_unsigned sp) by (rewrite ESP1; lia).
  destruct (law_errnoA c s m m1 (owned (Some g)) sp (wz (usp + -176)) tp lo Henv0 Htp LOSP) as [Henv1x Fr1].
  { rewrite ETP. eapply munch_weaken; [|exact MU1]. intros xq9 Hx. cbn [outside] in Hx |- *.
    destruct Hx as (Hx1 & Hx2 & Hx3).
    change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hx3.
    pose proof (outside_in _ _ _ _ Hx3 (in_gzfp_self addr dblocks iblocks g)) as Hn. unfold GZ_STATE_SIZE in Hn.
    (* lia over the whole context ran 555 s here; each conjunct needs
       one or three facts (usp is let-bound: EUSP ties it to bv_unsigned sp) *)
    split; [clear - Hx1 LO144 EUSP; lia| split; [clear - Hn; lia| split; [clear - Hx2; lia| exact I]]]. }
  { exact WM1. }
  { exact MI1. }
  { exists (wz 0). rewrite ETP. exact ER1. }
  assert (Henv1 : env_A addr env cl_live cl_frames RT Σ c s m1 (owned (Some g)) (wz (usp + -176)) tp lo).
  { split; [exact Henv1x| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| exact Hcf]]]]. }
  assert (Hmem1 : gz_mem asegs addr dblocks iblocks m1 g inp outp ni).
  { eapply gav_gzm_o; [exact Hfields0| exact Hmem| exact Er_ain| exact MU1| exact WM1| exact HWo]. }
  assert (Hz1' : gz_zstate asegs zrd zri d_tin d_tout i_tin i_tout m1 (addr (g_self g) + GZ_OFF_STRM) g ti to).
  { eapply gav_gzz_o; [exact Hz| exact MU1| exact WM1| | exact HWo].
    unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE. cbn [disjoint_from].
    unfold GZ_STATE_SIZE in *. split; [lia| split; [lia| split; [lia| exact I]]]. }
  assert (HWin : wr_at asegs m1 inp (g_size g)).
  { destruct Hmem1 as (Hin1 & _). destruct (Hin1 Hsz) as [_ Hw].
    unfold gz_bytes in Hw. rewrite length_map in Hw.
    change (Z.of_nat (length (b_data (g_in g)))) with (zlen (b_data (g_in g))) in Hw.
    rewrite Hinlen in Hw. replace (1 * g_size g) with (g_size g) in Hw by lia. exact Hw. }
  pose proof (af_acc_live RT AF Σ m1 _ _ ART1 INP) as (_ & ACCin).
  pose proof (READA (owned (Some g)) (g_fd g) inp (g_size g) ltac:(lia) ltac:(lia)) as RD.
  unfold call_contract_A in RD.
  eapply implMA_mono.
  { eapply RD.
    - exact Henv1.
    - cbv beta. split; [exact (Hrok g eq_refl Hmd)| split; [exact HWin| split; [reflexivity|
        split; [reflexivity| split; [reflexivity|]]]]].
      (* the in buffer is an owned block *)
      left. exists pin, (zlen (b_data (g_in g))).
      split; [exact (or_intror (in_owned_in dblocks iblocks g pin Hsz Epin))| lia].
    - cbv beta. constructor; [| constructor]. intros _. rewrite Einp. split; [exact ACCin|].
      left. exists (addr pin), (g_size g). split; [exact INP| lia].
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PMc mo0 Hfdo).
    - exact (pin_mat_stable PMc mo0 Hms).
    - exact ART1.
    - unfold call_ok. rewrite ESP1. split; [exact STK1|]. split; [exact LOW|]. split; [ul|]. split; [ul|].
      clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1. lia.
    - lia.
    - lia.
    - lia.
    - exact HA1. }
  intros r s' cf' (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2).
  destruct (ASTA_unpack RT Σ2 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & (Er & Ee0 & Hrd2)).
  subst r e0. split; [reflexivity|].
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite ESP1 in STK2.
  rewrite ret_pc_even in HC' by (unfold GAV_RD; lia).
  assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOW).
  pose proof Henv2 as (Henv2a & Htp2 & Hlive2 & Hcl2 & Hcf2).
  assert (INA2 : In (addr (g_self g), 248) (rt_live RT Σ2)) by (inversion Hlive2; assumption).
  change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hk2.
  (* what the read kept: the handle's cells, gzavail's frame (law_frame_above) *)
  pose proof (gav_keeps_cells _ _ _ _ _ _ _ GH1 Hk2 (in_gzfp_self addr dblocks iblocks g)) as GH2.
  rewrite gz_head_size in GH2. unfold GZ_STATE_SIZE in GH2. specialize (GH2 ltac:(lia) ltac:(lia)).
  pose proof (gav_keeps_cells _ _ _ _ _ _ _ ZP1 Hk2 (in_gzfp_self addr dblocks iblocks g)) as ZP2.
  rewrite zs_head_size in ZP2. unfold GZ_STATE_SIZE, ZSTREAM_PUB in ZP2. specialize (ZP2 ltac:(lia) ltac:(lia)).
  assert (FRE : forall yq : word, usp + -176 <= bv_unsigned yq -> m2 yq = m1 yq).
  { intros yq Hyq. apply (Labove c s s' m1 m2 (wz (usp + -176)) [] yq Hfr2); [rewrite ESP1; lia| exact I]. }
  pose proof (rw_cells_agree_nw asegs m1 m2 _ _ FR1 (fun yq Hyq => FRE yq (proj1 Hyq))) as FR2.
  assert (Hmem2 : gz_mem asegs addr dblocks iblocks m2 g inp outp ni).
  { eapply gzm_keeps; [exact Hfields0| exact Hmem1| exact Er_ain| exact Hk2]. }
  assert (Hz2 : gz_zstate asegs zrd zri d_tin d_tout i_tin i_tout m2 (addr (g_self g) + GZ_OFF_STRM) g ti to).
  { eapply gzz_keeps; [exact Hzrd| exact Hzri| exact Hz1'| exact Hk2]. }
  (* gz_avail after the read: eof = 1, next_in = in *)
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ2 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
            (asta_pin RT Σ2 _ _ cf' HC')).
  { intros ms <-.
    exact (gav_wafter RT AF (addr (g_self g)) (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g)
             (addr (fst (g_path g))) (g_size g) (g_want g) inp outp (g_direct g) how start past (g_level g)
             (g_strategy g) rst skip (g_seek g) (msg_addr addr g) (pad0_14 g pad0) pad1 ni ti no ao to p1 p2 HAp0 HA8
             Σ2 usp lo (g_err g) j b8 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp v0 v1 v2 e1 e2 e3 e4 e5 e6 e7
             r1' r2' r5' r6' r7' r8' r10' v3 v4 v5 v6 F2 fc2 m2
             ART2 LOW2 INA2 FR2 STK2 LO144 USPH LOS HAlo GH2 ZP2 Hinp MI2). }
  intros c6 HA6. exists Σ2.
  destruct (asta_unpin RT Σ2 (fun _ => True) (cfg_model cf') _ c6 HA6) as [HA6' _].
  split; [| split; [exact FRS2| split; [lia| split; [exact SP2| split; [exact VS2| split; [lia| exact LK2]]]]]].
  apply (asta_mono RT Σ2 (fun _ => True) _ _ c6 HA6').
  intros ms (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 &
             -> & MU3 & WM3 & MI3 & STK3 & GH3 & ZP3).
  (* the env: the head writes are the handle's own, then the frame pops *)
  assert (MU3' : munch ((lo, bv_unsigned (wz (usp + -176))) :: fp_of addr (owned (Some g))) m2 m3).
  { eapply munch_weaken; [|exact MU3]. intros xq Hxq. cbn [outside] in Hxq |- *. destruct Hxq as [_ Hxq].
    split; [|exact I]. change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hxq.
    pose proof (outside_in _ _ _ _ Hxq (in_gzfp_self addr dblocks iblocks g)) as Hn. unfold GZ_STATE_SIZE in Hn. lia. }
  destruct (Lown c s' m2 m3 _ _ tp lo Henv2a MU3' WM3 MI3) as [Henv3 Hfr3].
  pose proof (Lpop c s' m3 _ sp (wz (usp + -176)) tp lo s m _ Henv3 Henv0 ltac:(rewrite ESP1; lia)
                ltac:(rewrite ESP1; exact (gav_stk_sub m3 lo (usp + -176) usp STK3 ltac:(lia)))) as Henv4.
  pose proof (Lmono c s s' m1 m2 sp (wz (usp + -176)) [] ERRNO_IV Hfr2 ltac:(rewrite ESP1; lia) (fun _ _ => I)) as Fr2.
  pose proof (Lmono c s' s' m2 m3 sp (wz (usp + -176)) [] ERRNO_IV Hfr3 ltac:(rewrite ESP1; lia) (fun _ _ => I)) as Fr3.
  (* 1.4: the errno store's frame (law_errnoA) names errno's cell: ERRNO_IV at tp = TP_A *)
  assert (Fr1E : frame c s s m m1 sp ERRNO_IV) by (rewrite ETP in Fr1; exact Fr1).
  assert (ART3 : ART RT Σ2 m3).
  { apply (ART_of_munch RT AF Σ2 m2 m3 _ lo ART2 LOW2 MU3 WM3).
    apply wclient_cons; [| apply wclient_nil]. intros y0 Hy0. right; right; left. exists (addr (g_self g)), 248.
    split; [exact INA2| lia]. }
  split.
  - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc2|].
    split; [split; [exact Henv4| split; [exact Htp2| split; [exact Hlive2| split; [exact Hcl2| exact Hcf2]]]]|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Fr1E Fr2) Fr3)|].
    split; [apply keeps_nil|].
    split; [| split;
      [ unfold avail_keepP; cbn [fst snd]; repeat (split; [reflexivity|]); intros _; reflexivity
      | split; [exact (gav_zs_out m3 _ _ _ _ _ _ _ _ _ ZP3)| exact (ECA _ _ _ _ _ _ Henv4)] ]].
    unfold rd_pos. split; [|split; [exact (same_pos_refl g)|]].
    2: { unfold look_res. cbn [fst snd]. split; [intros _; exact Hsz| intros E; discriminate E]. }
    unfold rd_res, rd_after. cbn [fst snd]. split; [rewrite gzw_wz; reflexivity|].
    split; [left; reflexivity|]. split; [exact Hmd|].
    split; [|split; [exact (gav_er_after g Her Hmd)| intros g0 E _; injection E as <-; exact Hrd2]].
    split; [split; [reflexivity|]|].
    + rewrite (pad0_ag_14 g pad0 0 L16) in GH3.
      refine (gz_rel_hz asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
                m2 m3 g (gav_after g) nxt inp outp start skip ni inp no ti to how 1 past rst ao pad0 pad1 p1 p2
                nxt start skip no how 0 past rst ao Hfields0 Hmem2 Hz2 Hdisj Hrng _ WM3 GH3 ZP3
                (gav_fields_after g inp outp nxt start skip ni inp no how 0 past rst ao Hfields0 Hmd)
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      eapply munch_weaken; [|exact MU3]. intros xq Hxq. unfold hz_iv, GZ_OFF_STRM, ZSTREAM_PUB in Hxq.
      cbn [outside] in Hxq |- *. destruct Hxq as [Hxq _]. split; [lia| exact I].
    + intros g0 E. injection E as <-. split; [exact (gav_ok_after g Hgok)| split; assumption].
  - cbn [ms_mem]. split; [exact ART3| split; [exact MI3| exact STK3]].
Qed.

(** [gz_avail_stmtA] at any budget (the statement this theorem always had): the D form at the two words the
    handle's z_stream head holds. *)
Theorem gz_avail_ok_at : forall (cr : Z) (lv : nat), 0 <= cr ->
  gz_avail_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
    env frame cl_live cl_frames rd_eof RT nstep fk_of (fun _ => cr) (fun _ => lv).
Proof using READA Hheap Halign Hnobs AF zri_frame zrd_frame Hzri Hzrd Hlaws client Hstk read_stack Hpc gunr_munr gbind_mbind gret_mret law_errno_cellA law_errnoA.
  intros cr lv Hcrg.
  unfold gz_avail_stmtA, gz_contract_A, call_contract_A. intros g file Hsz.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre HBs Hlo Hsp Hfc Hfdo Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as [Hrl Hec].
  pose proof Hrl as ([Hf _] & _).
  destruct Hf as [[_ Hrel] _].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & _ & Hzs & _).
  pose proof (gav_zs_out m _ _ _ _ _ _ _ _ _ Hzs) as Hc.
  eapply implMA_mono.
  { exact (gz_avail_ok_atD cr lv Hcrg g file no ao Hsz ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
             s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ PMc cf Henv (conj Hrl (conj Hc Hec)) HBs Hlo Hsp Hfc Hfdo Hms
             HART Hcall Hceil Hfk Hcr Hlvr HA). }
  intros r s' cf' (Σ' & HC & Hrest). exists Σ'. split; [| exact Hrest].
  apply (asta_mono RT Σ' (fun _ => True) _ _ cf' HC).
  intros ms (Hpost & Haft). split; [| exact Haft].
  unfold gz_post in Hpost |- *.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     E & Hfc2 & Henv2 & Hfr2 & Hk2 & (HR & _ & _ & Hec2)).
  exists v0, v1, v2, e0, e1, e2, e3, e4, e5, e6, e7, v3, v4, v5, v6, F2, fc2, m2.
  exact (conj E (conj Hfc2 (conj Henv2 (conj Hfr2 (conj Hk2 (conj HR Hec2)))))).
Qed.

Theorem gz_avail_okA : gz_avail_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                         env frame cl_live cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Proof using READA Hheap Halign Hcr0 Hnobs AF zri_frame zrd_frame Hzri Hzrd Hlaws client Hstk read_stack Hpc gunr_munr gbind_mbind gret_mret law_errno_cellA law_errnoA. exact (gz_avail_ok_at (cr_of FGz_avail) (lv_of FGz_avail) Hcr0). Qed.

Theorem gz_avail_ok2A : gz_avail_stmt2A gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                          env frame cl_live cl_frames rd_eof RT nstep fk_of.
Proof using READA Hheap Halign Hnobs AF zri_frame zrd_frame Hzri Hzrd Hlaws client Hstk read_stack Hpc gunr_munr gbind_mbind gret_mret law_errno_cellA law_errnoA. exact (gz_avail_ok_at 0 O (Z.le_refl 0)). Qed.

End Main.
