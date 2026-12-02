(* SPDX-License-Identifier: MIT *)
(** * GzB.PGzavailB — gz_avail's contract on gzio's both image (zlib 1.4)

    gz_avail (0x8d954, an 80-byte frame saving ra and s0-s6, [got] at sp + 12; it calls gz_load, which the plain
    and ASan builds inline), on the empty-file paths ([avail_in = 0]):
    - [gav_wfatal]: a serious error recorded (err neither Z_OK nor Z_BUF_ERROR): -1;
    - [gav_weof]: [eof] set: 0;
    - [gav_wtoload]: otherwise the wrap / NULL check on [in + avail_in] (UBSan), to gz_load(state, in, size, &got),
      its return at [GAV_LD];
    - [gav_wafter]: gz_load returned 0 and [got] is 0: [avail_in += 0], [next_in = in]; 0.
    Each field load has its inline check; the state is a live chunk of the runtime, so each check's shadow byte
    is 0 ([solve_load_shz]).
    [gz_avail_okA]: [GzReadContractsB.gz_avail_stmtA], on these walks and GzBS/PGzloadB's [gz_load_okB] (the read
    there by [GzReadCallsB.read_eof_specA]), the handle after by [GzRFrame.gz_rel_hz]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require Import GzReadContracts GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzReadContractsB GzReadCallsB GzKeepB GzReadKitB WalkB KitB GzErrno14B UTrapB GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import BLoadStmtB PGzloadBW PGzloadB.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

(* UBSan's NULL check of a pointer sum ([snez] / [seqz], [xor]ed), as projects/zlib/gzio_fuzzer/proofs/lib/ubsan_halts_any_exit/GzU/URAvail.v closes it *)
Local Ltac ucmpB K :=
  exfalso; revert K;
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
  simpl; intros K; first [discriminate K | lia].

Definition GAV : Z := 0x8d914.
Definition GAV_LD : Z := 0x8dac8.

(** gz_avail's frame from its sp: 12 junk bytes, [got], then s6 down to s0, then ra. *)
Definition gav_frame (j0 jg : list byte) (s0 s1 s2 s3 s4 s5 s6 ra : word) : list cell :=
  [CB 12 j0; CB 4 jg; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** The return of gz_avail with result [r] and the memory fact [P]: callee-saved registers back. *)
Definition gav_ret (r usp : Z) (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (P : mem -> Prop) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 (m' : mem),
    ms' = MS (mkR ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ P m'.

(* ------------------------------------------------------------------------- *)
(* ------------------------------------------------------------------------- *)

(** Cells side by side, and apart (at [bsegs]). *)
Lemma gav_rw_cells_app : forall (m : mem) A cs1 cs2,
  rw_cells bsegs m A cs1 -> rw_cells bsegs m (A + Z.of_nat (cells_size cs1)) cs2 -> rw_cells bsegs m A (cs1 ++ cs2).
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

Lemma gav_rw_cells_split : forall (m : mem) A cs1 cs2, rw_cells bsegs m A (cs1 ++ cs2) ->
  rw_cells bsegs m A cs1 /\ rw_cells bsegs m (A + Z.of_nat (cells_size cs1)) cs2.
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

Lemma gav_rw_eq : forall (m : mem) A A' cs, rw_cells bsegs m A cs -> A = A' -> rw_cells bsegs m A' cs.
Proof. intros m A A' cs H E. subst A'. exact H. Qed.

(** The z_stream head's next_out / avail_out words (plain GzR/PAvail's [pa_zs_outP] at [bsegs]). *)
Lemma gav_zs_out : forall (m : mem) S ni ai ti no ao to (p1 p2 : list byte),
  rw_cells bsegs m S (zs_head ni ai ti no ao to p1 p2) -> rw_cells bsegs m (S + 24) [C8 (wz no); C4 (wz ao)].
Proof.
  intros m S ni ai ti no ao to p1 p2 H. unfold zs_head in H.
  change [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti); C8 (wz no); C4 (wz ao); CB 4 p2; C8 (wz to)]
    with ([C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti)] ++ [C8 (wz no); C4 (wz ao)] ++ [CB 4 p2; C8 (wz to)]) in H.
  apply gav_rw_cells_split in H. destruct H as [_ H]. apply gav_rw_cells_split in H. destruct H as [H2 _].
  change (Z.of_nat (cells_size [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti)])) with 24 in H2. exact H2.
Qed.

(** The z_stream head with next_out / avail_out as their own cells hold them (plain GzR/PDecomp's [pd_zs_fix] at
    [bsegs]). *)
Lemma gav_zs_fix : forall (m : mem) S ni ai ti no ao to (p1 p2 : list byte) no' ao',
  rw_cells bsegs m S (zs_head ni ai ti no ao to p1 p2) -> rw_cells bsegs m (S + 24) [C8 (wz no'); C4 (wz ao')] ->
  rw_cells bsegs m S (zs_head ni ai ti no' ao' to p1 p2).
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

(** Cells inside a block a callee keeps (used by PGzdecompB, PGzgetsOkB, PGzungetcOkB). *)
Lemma gav_keeps_cells : forall K (m m' : mem) A cs lo hi, rw_cells bsegs m A cs -> keeps bsegs K m m' ->
  In (lo, hi) K -> lo <= A -> A + Z.of_nat (cells_size cs) <= hi -> rw_cells bsegs m' A cs.
Proof. intros K m m' A cs lo hi Hc Hk Hin H1 H2. exact (rw_cells_keeps K m m' A cs lo hi Hk Hin H1 H2 Hc). Qed.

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
       GzReadContracts.rd_live bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof g file s m a0
       /\ rw_cells bsegs m (file + GZ_OFF_STRM + 24) [C8 (wz no); C4 (wz ao)] /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r s' m' a0' =>
       GzReadContracts.rd_pos bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof g file r s' m' a0'
       /\ avail_keepP g r /\ rw_cells bsegs m' (file + GZ_OFF_STRM + 24) [C8 (wz no); C4 (wz ao)]
       (* gz_load's errno store; X = ERRNO_IV *)
       /\ errno_cellA m').
End StmtD.

Section Walks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (A : Z) (have nxt pos mode fd path size want inp outp direct how start past level strategy reset skip seek msg : Z).
Variables (pad0 pad1 : list byte) (ni ti no ao to : Z) (zp1 zp2 : list byte).

Local Notation head eof err :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek err msg
           pad0 pad1).
Local Notation zpub ni' := (zs_head ni' 0 ti no ao to zp1 zp2).

Hypothesis HA0 : 0 < A.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAh : A + 248 < 2 ^ 47.

(** To gz_load(state, in, size, &got): the frame pushed. *)
Lemma gav_wtoload : forall (Σ : rts RT) (usp lo err : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk bsegs m lo usp -> lo <= usp - 80 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  client_consts m -> rw_cells bsegs m A (head 0 err) -> rw_cells bsegs m (A + 136) (zpub ni) ->
  (err = 0 \/ err = -5) -> 0 <= size < 2 ^ 31 -> 0 < inp < 2 ^ 47 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' : word) (j0 jg : list byte),
      ms' = MS (mkR (wz GAV_LD) (wz (usp + -80)) gp tp t0' t1' t2' (wz (A + 144)) (wz (A + 48)) (wz A) (wz inp)
                    (wz size) (wz (usp + -80 + 12)) a4' a5' a6' a7'
                    (wz (A + 136)) (wz SHB) (wz ((A + 136) ≫ 3)) (wz ((A + 144) ≫ 3 + SHB)) (wz ((A + 48) ≫ 3 + SHB))
                    s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F (wz GLD) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' (usp + -80) (gav_frame j0 jg s0 s1 s2 s3 s4 s5 s6 ra)
      /\ stk bsegs m' lo (usp + -80)
      /\ rw_cells bsegs m' A (head 0 err) /\ rw_cells bsegs m' (A + 136) (zpub ni)
      /\ munch [(usp - 80, usp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc GAV m).
Proof using HAh HA8 HA0 AF.
  intros until m. intros HA LOW IN ST LO SPH LOS HAlo CC GH ZP Herr Hsz Hinp MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GAV, GAV_LD, GLD, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gz_head in GH. unfold zs_head in ZP.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 80, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 80, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 80%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 80 _ [] [12; 4; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 9 lstep.
  zstep. zstep. ubr Ka.
  do 3 zstep.
  (* err *)
  do 5 zstep. first [if_lit | br K0].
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
  all: do 5 zstep.
  all: first [if_lit | br K6].
  (* in's shadow, avail_in's again, in, and the wrap / NULL check on in + avail_in *)
  all: do 4 zstep.
  all: first [if_lit | br K7].
  all: do 3 zstep.
  all: first [if_lit | br K8].
  all: zstep; zstep; zstep; first [ubr Kw1 | brf Kw1; [exfalso; lia |]].
  all: zstep; zstep; zstep; zstep; first [brf Kw2; [ucmpB Kw2 |] | ubr Kw2].
  (* size, size - avail_in, &got, the call *)
  all: do 5 zstep.
  all: first [if_lit | br K9].
  all: zstep.
  all: try rewrite sx32_wz by lia.
  all: zstep; zstep; zstep.
  all: replace (0 + inp) with inp by lia.
  all: assert (Esw : bv_swrap 32 (size - bv_unsigned (zx32 (wz 0))) = size)
         by (change (bv_unsigned (zx32 (wz 0))) with 0; unfold bv_swrap, bv_wrap;
             change (bv_half_modulus 32) with 2147483648; change (bv_modulus 32) with 4294967296;
             Z.div_mod_to_equations; lia).
  all: rewrite ?Esw.
  all: apply evt_done; do 14 eexists; split; [reflexivity|].
  all: split; [unfold gav_frame; exact FR|]; split; [exact ST|]; split; [exact GH|]; split; [exact ZP|].
  all: split; [first [exact MU | replace (usp - 80) with (usp + -80) by lia; exact MU]|]; split; [exact WM| exact MI].
Qed.

(** A serious error: -1. *)
Lemma gav_wfatal : forall (Σ : rts RT) (usp lo eof err : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk bsegs m lo usp -> lo <= usp - 80 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  client_consts m -> rw_cells bsegs m A (head eof err) ->
  err <> 0 -> err <> -5 -> - 2 ^ 31 <= err < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (gav_ret (-1) usp ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (fun m' => munch [(usp - 80, usp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo usp))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc GAV m).
Proof using HAh HA8 HA0 AF.
  intros until m. intros HA LOW IN ST LO SPH LOS HAlo CC GH He1 He2 Her MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GAV, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gz_head in GH.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 80, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 80, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 80%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 80 _ [] [12; 4; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 9 lstep.
  zstep. zstep. ubr Ka.
  do 3 zstep.
  do 5 zstep. first [if_lit | br K0].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K1;
    [first [apply mod64_int_eq_l in K1; [exfalso; lia | lia | lia]
           | exfalso; apply He1; clear - K1 Her; Z.div_mod_to_equations; lia] |].
  zstep. zstep. brf K2; [| exfalso; apply He2; clear - K2 Her; Z.div_mod_to_equations; lia].
  zstep. zstep.
  do 10 zstep. release_frame FR ST usp.
  apply evt_done. unfold gav_ret. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 80) with (usp + -80) by lia; exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
Qed.

(** [eof] set: 0. *)
Lemma gav_weof : forall (Σ : rts RT) (usp lo eof err : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk bsegs m lo usp -> lo <= usp - 80 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  client_consts m -> rw_cells bsegs m A (head eof err) ->
  (err = 0 \/ err = -5) -> eof <> 0 -> - 2 ^ 31 <= eof < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (gav_ret 0 usp ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (fun m' => munch [(usp - 80, usp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo usp))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc GAV m).
Proof using HAh HA8 HA0 AF.
  intros until m. intros HA LOW IN ST LO SPH LOS HAlo CC GH Herr He Her MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GAV, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gz_head in GH.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 80, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 80, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 80%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 80 _ [] [12; 4; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 9 lstep.
  zstep. zstep. ubr Ka.
  do 3 zstep.
  do 5 zstep. first [if_lit | br K0].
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
  all: do 10 zstep.
  all: release_frame FR ST usp.
  all: apply evt_done; unfold gav_ret; do 15 eexists; split; [reflexivity|].
  all: split; [replace (usp - 80) with (usp + -80) by lia; exact MU|]; split; [exact WM|]; split; [exact MI| exact ST].
Qed.

(** gz_load returned 0 and [got] is 0: [avail_in += 0], [next_in = in]; the saved registers back, 0. *)
Lemma gav_wafter : forall (Σ : rts RT) (usp lo err : Z) (j0 : list byte)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -80)
    [CB 12 j0; C4 (wz 0); C8 cs6; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0; C8 cra] ->
  stk bsegs m lo (usp + -80) -> lo <= usp - 80 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (head 1 err) -> rw_cells bsegs m (A + 136) (zpub ni) -> 0 < inp < 2 ^ 47 -> mem_inv bsegs m ->
  evt bsegs (gav_ret 0 usp cra gp tp cs0 cs1 cs2 cs3 cs4 cs5 cs6 s7 s8 s9 s10 s11 F fc
               (fun m' => munch [(A + 136, A + 184)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo usp
                          /\ rw_cells bsegs m' A (head 1 err) /\ rw_cells bsegs m' (A + 136) (zpub inp)))
    (MS (mkR (wz GAV_LD) (wz (usp + -80)) gp tp t0 t1 t2 (wz (A + 144)) (wz (A + 48)) (wz 0) a1 a2 a3 a4 a5 a6 a7
             (wz (A + 136)) (wz SHB) (wz ((A + 136) ≫ 3)) (wz ((A + 144) ≫ 3 + SHB)) (wz ((A + 48) ≫ 3 + SHB))
             s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GAV_LD) fc None m (seg_rom bsegs)).
Proof using HAh HA8 HA0 AF.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo GH ZP Hinp MI.
  unfold GAV_LD in *. unfold gz_head in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(A + 136, A + 184)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A + 136, A + 184)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  zstep. zstep. zstep. first [if_lit | br K0].
  zstep. zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K1].
  zstep. try rewrite sx32_wz by lia. zstep. lstep.
  zstep. zstep. first [if_lit | br K2].
  zstep. zstep. zstep. first [if_lit | br K3].
  zstep. lstep.
  do 10 zstep. release_frame FR ST usp.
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
(* gz_avail's frame is 80 (add sp,sp,-80 at 0x8d954) and gz_load's, below it, 128
   (add sp,sp,-128 at 0x8d1bc): the read and the runtime run below both. *)
Hypothesis Hstk : 208 + RT_STACK <= stack_of FGz_avail /\ 208 + read_stack <= stack_of FGz_avail.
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
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono bsegs m m' ->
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
(** gz_load clears errno before its read (in the both link inside gz_load,
    GzBS/PGzloadB), so the two errno laws of GzB.GzErrno14B, proved once by the instance. *)
Hypothesis law_errno_cellA : errno_cell_lawA addr env.
Hypothesis law_errnoA : errno_write_lawA addr env frame.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzh := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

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
  g_err g <> Z_OK -> g_err g <> Z_BUF_ERROR -> implMA bsegs node nstep obsF (mret (g, -1)) s Q c ->
  implMA bsegs node nstep obsF (gz_avail gops gfuel g) s Q c.
Proof using gret_mret.
  intros g s Q c H1 H2 H. unfold gz_avail.
  destruct (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) eqn:E1.
  - rewrite gret_mret. exact H.
  - exfalso. apply negb_false_iff in E1. apply orb_true_iff in E1.
    destruct E1 as [E|E]; apply Z.eqb_eq in E; contradiction.
Qed.

Lemma gav_model_eof : forall (g : G) s Q c,
  (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) -> g_eof g <> 0 -> implMA bsegs node nstep obsF (mret (g, 0)) s Q c ->
  implMA bsegs node nstep obsF (gz_avail gops gfuel g) s Q c.
Proof using gret_mret.
  intros g s Q c He H0 H. unfold gz_avail.
  destruct (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) eqn:E1.
  { exfalso. destruct He as [He|He]; rewrite He in E1; cbv in E1; discriminate E1. }
  destruct (negb (g_eof g =? 0)) eqn:E2.
  - rewrite gret_mret. exact H.
  - exfalso. apply negb_false_iff in E2. apply Z.eqb_eq in E2. contradiction.
Qed.

(** The load path: gz_load(state, in, size) clears [again], sets eof and returns 0 with nothing read; the handle
    is [gav_after g], the result 0. *)
Lemma gav_model_load : forall (g : G) s (Q : G * Z -> St -> config -> Prop) c,
  (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) -> g_eof g = 0 -> s_ain (g_strm g) = 0 ->
  implMA bsegs node nstep obsF (gz_load gops gfuel g (g_size g)) s
    (fun r s' c' => r = (set_eof 1 (set_again 0 g), [], 0) /\ implMA bsegs node nstep obsF (mret (gav_after g, 0)) s' Q c') c ->
  implMA bsegs node nstep obsF (gz_avail gops gfuel g) s Q c.
Proof using Hnobs gbind_mbind gret_mret.
  intros g s Q c He Eeof Eain H. unfold gz_avail.
  destruct (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) eqn:E1.
  { exfalso. destruct He as [He|He]; rewrite He in E1; cbv in E1; discriminate E1. }
  destruct (negb (g_eof g =? 0)) eqn:E2.
  { exfalso. rewrite Eeof in E2. cbv in E2. discriminate E2. }
  cbv zeta. rewrite Eain. replace (negb (0 =? 0)) with false by reflexivity. cbv beta iota.
  rewrite Z.sub_0_r.
  rewrite gbind_mbind. apply (implMA_bindK nstep Hnobs).
  eapply implMA_mono; [exact H|]. intros r s' c' [-> Hk].
  cbv beta iota. replace (0 =? -1) with false by reflexivity. cbv beta iota.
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
  pose proof Hstk as [Hstk1 Hstk2].
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf).
  (* errno's cell at any env of this caller (law_errno_cellA at tp = TP_A) *)
  assert (ECA : forall c0 s0' m0 O0 sp0 lo0, env c0 s0' m0 O0 sp0 tp lo0 -> errno_cellA m0).
  { intros c0 s0' m0 O0 sp0 lo0 E0. destruct (law_errno_cellA _ _ _ _ _ _ _ E0 Htp) as ([e0 Er0] & _).
    exists e0. assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite Htp; apply unsigned_lit; unfold TP_A; lia).
    rewrite ETP0 in Er0. exact Er0. }
  pose proof Hcall as (ST0 & LOW & LRT & USPH & USP16).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (af_sp0_win RT AF Σ m HART) as SPW. pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hssep.
  set (usp := bv_unsigned sp) in *.
  assert (EUSP : bv_unsigned sp = usp) by reflexivity.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (LOS : 0x7fff7f800000 <= lo) by ul.
  assert (LO80 : lo <= usp - 80) by ul.
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
  (* the frame push's writes: the runtime, the env and the owned blocks after them *)
  assert (AM : forall m', munch [(usp - 80, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HART LOW MU' WM').
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. ul. }
  assert (ENV : forall m', munch [(usp - 80, usp)] m m' -> wmono bsegs m m' -> mem_inv bsegs m' ->
                  env c s m' (owned (Some g)) sp tp lo /\ frame c s s m m' sp []).
  { intros m' MU' WM' MI'. apply (Lown c s m m' (owned (Some g)) sp tp lo Henv0); [| exact WM'| exact MI'].
    eapply munch_weaken; [| exact MU']. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  assert (KEEP : forall m', munch [(usp - 80, usp)] m m' -> wmono bsegs m m' ->
                   keeps bsegs (fp_of addr (owned (Some g))) m m').
  { intros m' MU' WM'. apply (disj_all_keeps bsegs _ _ m m' MU' WM'). unfold disj_all. refine (Forall_impl _ _ Hssep).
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
               HART LOW INA ST0 LO80 USPH LOS HAlo CC Hhead Nerr Nerr5 ltac:(lia) MI). }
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
        | split; [apply (rw_cells_agree_nw bsegs m m' _ _ Hc); intros xq9 Hxq9; apply MU'; cbn [outside]; split; [| exact I];
          cbv beta in Hxq9; change (Z.of_nat (cells_size [C8 (wz no); C4 (wz ao)])) with 12 in Hxq9;
          unfold GZ_OFF_STRM in Hxq9; clear - Hxq9 HAlo LO80; lia| exact (ECA _ _ _ _ _ _ Henv')] ]].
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
               HART LOW INA ST0 LO80 USPH LOS HAlo CC Hhead Eob ltac:(lia) ltac:(lia) MI). }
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
        | split; [apply (rw_cells_agree_nw bsegs m m' _ _ Hc); intros xq9 Hxq9; apply MU'; cbn [outside]; split; [| exact I];
          cbv beta in Hxq9; change (Z.of_nat (cells_size [C8 (wz no); C4 (wz ao)])) with 12 in Hxq9;
          unfold GZ_OFF_STRM in Hxq9; clear - Hxq9 HAlo LO80; lia| exact (ECA _ _ _ _ _ _ Henv')] ]].
      unfold rd_pos, rd_res, rd_after. cbn [fst snd].
      split; [split; [rewrite gzw_wz; reflexivity| split; [left; reflexivity|
                split; [exact Hmd| split; [exact Hfm| split; [exact Her| exact Hrok]]]]]|].
      split; [exact (same_pos_refl g)|].
      unfold look_res. cbn [fst snd]. split; [intros _; exact Hsz| intros E; discriminate E].
    - cbn [ms_mem]. split; [exact (AM m' MU' WM')| split; [exact MI'| exact ST']]. }
  (* gz_load(state, in, size, &got) *)
  assert (Eeof0 : eof = 0) by lia. clear Eef. subst eof.
  apply gav_model_load; [unfold Z_OK, Z_BUF_ERROR; exact Eob| exact E0| exact Er_ain|].
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
  { intros ms <-.
    exact (gav_wtoload RT AF (addr (g_self g)) (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g)
             (addr (fst (g_path g))) (g_size g) (g_want g) inp outp (g_direct g) how start past (g_level g)
             (g_strategy g) rst skip (g_seek g) (msg_addr addr g) (pad0_14 g pad0) pad1 ni ti no ao to p1 p2 HAp0 HA8 HAh
             Σ usp lo (g_err g)
             ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
             HART LOW INA ST0 LO80 USPH LOS HAlo CC Hhead Hzs Eob
             ltac:(clear - Hsz Er_size Er_want; lia) Hinp MI). }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ _ _ c1 HA1x) as (ms1 & (m1 & u0 & u1 & u2 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & j0 & jg &
                                                     -> & FR1 & STK1 & GH1 & ZP1 & MU1 & WM1 & MI1) & HA1).
  clear HA1x.
  pose proof (AM m1 MU1 WM1) as ART1.
  assert (ESP1 : bv_unsigned (wz (usp + -80)) = usp + -80) by (apply unsigned_lit; ul).
  destruct (ENV m1 MU1 WM1 MI1) as [Henv1 Hfr1].
  pose proof (KEEP m1 MU1 WM1) as K1.
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m1 _ g Hf
                (fun Ha => False_ind _ (Ha Er_ain)) K1) as Hf1.
  change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in K1.
  assert (Hmem1 : gz_mem bsegs addr dblocks iblocks m1 g inp outp ni).
  { eapply gzm_keeps; [exact Hfields0| exact Hmem| exact Er_ain| exact K1]. }
  assert (HWin : wr_at bsegs m1 inp (g_size g)).
  { destruct Hmem1 as (Hin1 & _). destruct (Hin1 Hsz) as [_ Hw].
    unfold gz_bytes in Hw. rewrite length_map in Hw.
    change (Z.of_nat (length (b_data (g_in g)))) with (zlen (b_data (g_in g))) in Hw.
    rewrite Hinlen in Hw. replace (1 * g_size g) with (g_size g) in Hw by lia. exact Hw. }
  pose proof (af_acc_live RT AF Σ m1 _ _ ART1 INP) as (_ & ACCin).
  (* the D form's two words, past the frame push *)
  assert (Hc1 : rw_cells bsegs m1 (addr (g_self g) + GZ_OFF_STRM + 24) [C8 (wz no); C4 (wz ao)]).
  { apply (rw_cells_agree_nw bsegs m m1 _ _ Hc); intros xq9 Hxq9; apply MU1; cbn [outside]; split; [| exact I];
      cbv beta in Hxq9; change (Z.of_nat (cells_size [C8 (wz no); C4 (wz ao)])) with 12 in Hxq9;
      unfold GZ_OFF_STRM in Hxq9; clear - Hxq9 HAlo LO80; lia. }
  (* got, the frame's cell at sp + 12 *)
  unfold gav_frame in FR1.
  destruct (gav_rw_cells_split m1 (usp + -80) [CB 12 j0] _ FR1) as [J0 FRb].
  destruct (gav_rw_cells_split m1 _ [CB 4 jg] _ FRb) as [JG FRs].
  cbn [cells_size csize Nat.add] in FRb, JG, FRs.
  assert (JG' : rw_cells bsegs m1 (usp + -80 + 12) [CB 4 jg]) by (eapply gav_rw_eq; [exact JG| lia]).
  assert (FRs' : rw_cells bsegs m1 (usp + -80 + 16) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
    by (eapply gav_rw_eq; [exact FRs| lia]).
  clear FRb JG FRs.
  (* gz_load at budget 0, below gz_avail's frame (GzBS/PGzloadB) *)
  assert (HLS : 128 + RT_STACK <= stack_of FGz_avail - 80 /\ 128 + read_stack <= stack_of FGz_avail - 80) by lia.
  pose proof (gz_load_okB gops gret_mret gbind_mbind gunr_munr gfuel read_stack (stack_of FGz_avail - 80) HLS addr zrd zri
                d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames rd_eof Hlaws Hzrd Hzri
                zrd_frame zri_frame RT AF nstep Hnobs Halign Hheap READA law_errno_cellA law_errnoA 0 O (Z.le_refl 0))
    as LD.
  unfold gz_load_stmtB in LD.
  eapply implMA_mono.
  { eapply (LD g (addr (g_self g)) inp (g_size g) (usp + -80 + 12) jg no ao ltac:(lia)).
    - split; [exact Henv1| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| exact Hcf]]]].
    - split; [split; [exact Hf1| reflexivity]| split; [exact Hmd| split; [exact Her| exact Hrok]]].
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - exact HWin.
    - exists pin, (zlen (b_data (g_in g))). split; [exact (or_intror (in_owned_in dblocks iblocks g pin Hsz Epin))| lia].
    - intros _. split; [exact (acc_sub bsegs m1 (addr pin) (g_size g) inp (g_size g) ACCin ltac:(lia) ltac:(lia))|].
      left. exists (addr pin), (g_size g). split; [exact INP| lia].
    - exact Hc1.
    - exact JG'.
    - clear - USP16. Z.div_mod_to_equations. lia.
    - lia.
    - lia.
    - rewrite ESP1. lia.
    - lia.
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
  intros r s' cf' (Σ2 & HRx & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2).
  destruct (ASTA_unpack RT Σ2 _ _ cf' HRx) as (ms' & (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 &
                                                    v6 & F2 & fc2 & m2 & -> & Hfc2 & Henv2 & Hfr2 & KEEP2 & Er & Ee0 & Hrd2 &
                                                    HC2 & Hc2 & Haft) & HRx').
  clear HRx.
  subst r e0. split; [reflexivity|].
  destruct Haft as (ART2 & MI2 & STK2). rewrite ESP1 in STK2.
  rewrite ret_pc_even in HRx' by (unfold GAV_LD; lia).
  assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOW).
  pose proof Henv2 as (Henv2a & Htp2 & Hlive2 & Hcl2 & Hcf2).
  assert (INA2 : In (addr (g_self g), 248) (rt_live RT Σ2)) by (inversion Hlive2; assumption).
  (* gz_avail's frame after gz_load: only got changed (to 0) *)
  rewrite ESP1 in KEEP2.
  assert (FR2 : rw_cells bsegs m2 (usp + -80)
                  [CB 12 j0; C4 (wz 0); C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { change [CB 12 j0; C4 (wz 0); C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
      with ([CB 12 j0] ++ [C4 (wz 0)] ++ [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    apply gav_rw_cells_app.
    - apply (rw_cells_agree_nw bsegs m1 m2 _ _ J0). intros xq Hxq. cbn [cells_size csize] in Hxq.
      apply KEEP2; [lia| cbn [outside]; split; [lia| exact I]].
    - cbn [cells_size csize Nat.add]. apply gav_rw_cells_app.
      + eapply gav_rw_eq; [exact HC2| lia].
      + cbn [cells_size csize Nat.add].
        eapply gav_rw_eq; [apply (rw_cells_agree_nw bsegs m1 m2 _ _ FRs'); intros xq Hxq;
          cbn [cells_size csize Nat.add] in Hxq; apply KEEP2; [lia| cbn [outside]; split; [lia| exact I]] | lia]. }
  (* the handle after gz_load: again = 0, eof = 1 *)
  destruct Hrd2 as (Hgzf2 & Her2 & Hrok2).
  pose proof Hgzf2 as Hgzf2'. destruct Hgzf2' as [[Hfile2 Hrel2] Hok2].
  destruct Hrel2 as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2 & ao2 &
                     pad02 & pad12 & p12 & p22 & Hhead2 & Hzs2 & Hfields2 & Hmem2 & Hz2 & Hdisj2 & Hrng2).
  pose proof (gav_zs_fix m2 _ _ _ _ _ _ _ _ _ no ao Hzs2 Hc2) as Hzs2f.
  assert (Hfields2f : gz_fields addr (set_eof 1 (set_again 0 g)) inp2 outp2 nxt2 start2 skip2 ni2 no how2 eof2 past2
                        rst2 ao).
  { destruct Hfields2 as (Hq1 & Hq2 & Hq3 & Hq4 & Hq5 & Hq6 & Hq7 & _).
    refine (conj Hq1 (conj Hq2 (conj Hq3 (conj Hq4 (conj Hq5 (conj Hq6 (conj Hq7 _))))))).
    try (apply conj); intros Hcw; exfalso; try unfold comp_live in Hcw;
      lazymatch type of Hcw with _ /\ _ => destruct Hcw as (_ & Hcw & _) | _ => idtac end;
      change (g_mode g = GZ_WRITE) in Hcw; rewrite Hmd in Hcw; unfold GZ_READ, GZ_WRITE in Hcw;
      first [discriminate Hcw | (clear - Hcw; lia)]. }
  pose proof Hfields2f as Hfields20.
  destruct Hfields2f as (Hfin2 & _ & _ & Hfrd2 & _ & _ & _ & _).
  destruct (Hfrd2 Hmd) as (_ & _ & Eef2 & _). cbn [g_eof set_eof] in Eef2.
  destruct (Hfin2 Hsz) as (pin2 & Epin2 & Einp2). cbn [g_in set_eof set_again] in Epin2.
  rewrite Epin in Epin2. injection Epin2 as <-.
  assert (Hinp2 : 0 < inp2 < 2 ^ 47) by (rewrite Einp2; ul).
  cbn [g_strm set_eof set_again] in Hzs2f. rewrite Er_ain in Hzs2f. unfold GZ_OFF_STRM in Hzs2f.
  subst eof2.
  (* gz_avail after gz_load: avail_in += 0, next_in = in, 0 *)
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ2 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
            (asta_pin RT Σ2 _ _ cf' HRx')).
  { intros ms <-.
    exact (gav_wafter RT AF (addr (g_self g)) (x_have (g_x g)) nxt2 (x_pos (g_x g)) (g_mode g) (g_fd g)
             (addr (fst (g_path g))) (g_size g) (g_want g) inp2 outp2 (g_direct g) how2 start2 past2 (g_level g)
             (g_strategy g) rst2 skip2 (g_seek g) (msg_addr addr g) (pad0_14 (set_eof 1 (set_again 0 g)) pad02) pad12
             ni2 ti2 no ao to2 p12 p22
             HAp0 HA8 HAh Σ2 usp lo (g_err g) j0 ra s0 s1 s2 s3 s4 s5 s6 gp tp v0 v1 v2 e1 e2 e3 e4 e5 e6 e7
             s7 s8 s9 s10 s11 v3 v4 v5 v6 F2 fc2 m2
             ART2 LOW2 INA2 FR2 STK2 LO80 USPH LOS HAlo Hhead2 Hzs2f Hinp2 MI2). }
  intros c6 HA6. exists Σ2.
  destruct (asta_unpin RT Σ2 (fun _ => True) (cfg_model cf') _ c6 HA6) as [HA6' _].
  split; [| split; [exact FRS2| split; [lia| split; [exact SP2| split; [exact VS2| split; [lia| exact LK2]]]]]].
  apply (asta_mono RT Σ2 (fun _ => True) _ _ c6 HA6').
  intros ms (u0' & u1' & u2' & d1 & d2 & d3 & d4 & d5 & d6 & d7 & u3' & u4' & u5' & u6' & m3 &
             -> & MU3 & WM3 & MI3 & STK3 & GH3 & ZP3).
  (* the env: the stream writes are the handle's own (env and frame at sp from gz_load's post) *)
  assert (MU3' : munch ((lo, bv_unsigned sp) :: fp_of addr (owned (Some (set_eof 1 (set_again 0 g))))) m2 m3).
  { eapply munch_weaken; [|exact MU3]. intros xq Hxq. cbn [outside] in Hxq |- *. destruct Hxq as [_ Hxq].
    split; [|exact I]. change (fp_of addr (owned (Some (set_eof 1 (set_again 0 g)))))
                         with (gz_fp addr dblocks iblocks (set_eof 1 (set_again 0 g))) in Hxq.
    pose proof (outside_in _ _ _ _ Hxq (in_gzfp_self addr dblocks iblocks (set_eof 1 (set_again 0 g)))) as Hn.
    cbn [g_self set_eof set_again] in Hn. unfold GZ_STATE_SIZE in Hn. lia. }
  destruct (Lown c s' m2 m3 _ _ tp lo Henv2a MU3' WM3 MI3) as [Henv3 Hfr3].
  pose proof (Lloc c s m m1 sp [] (usp - 80) MU1 WM1 ltac:(do 3 eexists; split; [exact Henv0| lia])) as Fr1.
  assert (ART3 : ART RT Σ2 m3).
  { apply (ART_of_munch RT AF Σ2 m2 m3 _ lo ART2 LOW2 MU3 WM3).
    apply wclient_cons; [| apply wclient_nil]. intros y0 Hy0. right; right; left. exists (addr (g_self g)), 248.
    split; [exact INA2| lia]. }
  split.
  - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc2|].
    split; [split; [exact Henv3| split; [exact Htp2| split; [exact Hlive2| split; [exact Hcl2| exact Hcf2]]]]|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _
                     (Ltrans _ _ _ _ _ _ _ _ _ (Lmono c s s m m1 sp sp [] ERRNO_IV Fr1 (Z.le_refl _) (fun _ _ => I)) Hfr2)
                     (Lmono c s' s' m2 m3 sp sp [] ERRNO_IV Hfr3 (Z.le_refl _) (fun _ _ => I)))|].
    split; [apply keeps_nil|].
    split; [| split;
      [ unfold avail_keepP; cbn [fst snd]; repeat (split; [reflexivity|]); intros _; reflexivity
      | split; [exact (gav_zs_out m3 _ _ _ _ _ _ _ _ _ ZP3)| exact (ECA _ _ _ _ _ _ Henv3)] ]].
    unfold rd_pos. split; [|split; [exact (same_pos_refl g)|]].
    2: { unfold look_res. cbn [fst snd]. split; [intros _; exact Hsz| intros E; discriminate E]. }
    unfold rd_res, rd_after. cbn [fst snd]. split; [rewrite gzw_wz; reflexivity|].
    split; [left; reflexivity|]. split; [exact Hmd|].
    split; [|split; [exact (gav_er_after g Her Hmd)|
                     intros g0 E Hm0; injection E as <-; exact (Hrok2 (set_eof 1 (set_again 0 g)) eq_refl Hm0)]].
    split; [split; [reflexivity|]|].
    + change (gav_after g) with (gav_after (set_eof 1 (set_again 0 g))).
      refine (gz_rel_hz bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
                m2 m3 (set_eof 1 (set_again 0 g)) (gav_after (set_eof 1 (set_again 0 g))) nxt2 inp2 outp2 start2 skip2
                ni2 inp2 no ti2 to2 how2 1 past2 rst2 ao pad02 pad12 p12 p22
                nxt2 start2 skip2 no how2 1 past2 rst2 ao Hfields20 Hmem2 Hz2 Hdisj2 Hrng2 _ WM3 GH3 ZP3
                (gav_fields_after (set_eof 1 (set_again 0 g)) inp2 outp2 nxt2 start2 skip2 ni2 inp2 no how2 1 past2 rst2 ao
                   Hfields20 Hmd)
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
