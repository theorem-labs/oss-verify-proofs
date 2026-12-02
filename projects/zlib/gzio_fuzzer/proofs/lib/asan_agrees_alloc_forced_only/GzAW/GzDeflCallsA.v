(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes ImageA Arr FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import GzContractsA.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** "1.3.1" in gzio_fuzzer's ASan .rodata (.str.4): the version gz_init passes to deflateInit2_ in a6. *)
Definition GZDA_ZVERSION : Z := 0x21400.

Section DeflCallsA.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (@M St) ptr DS IS.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variables (d_tin d_tout : DS -> Z).
Variable dblocks : DS -> list (ptr * Z).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
(** The callees' entries on the ASan image, their stack budgets and their fake frames. *)
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Variable cfk_of : gz_callee -> nat.
(** The credit (GzAW.GzCreditA's [C] and [phi]; the instance's [psi] and deflateReset's constant [KR]). *)
Variable C : Z.
Variable phi : DS -> Z.
Variable psi : DS -> Z -> Z -> Z.
Variable KR : Z.
(** deflateInit2_'s credit (its five allocations' charges) and the bound on a fresh stream's [phi]. *)
Variable CRD : Z.
Variable PHI0 : Z.
Variable KP : Z.

Local Notation call := (call_contract_A addr env frame cl_live cl_frames RT nstep).
Local Notation car := (call_contract_Ar addr env frame cl_live cl_frames RT nstep).
Local Notation ret := (gret gops).
Local Notation owned_in := (owned_in addr).
Local Notation dstate_fp := (dstate_fp addr dblocks).
Local Notation kx_off := (kx_off addr).
Local Notation in_place := (in_place addr dblocks).

Definition dhome (O : list (ptr * Z)) (S : Z) (d : DS) : Prop :=
  incl (dblocks d) O
  /\ exists q n, In (q, n) O /\ ~ In (addr q, n) (map (fun pn => (addr (fst pn), snd pn)) (dblocks d))
                 /\ addr q <= S /\ S + ZSTREAM_SIZE <= addr q + n /\ addr q mod 8 = 0 /\ n mod 8 = 0 /\ S mod 8 = 0.

Definition in_placeA (O : list (ptr * Z)) (sp : word) (S ni : Z) (d : DS) (inb : list Z) (m : mem) : Prop :=
  inb = []
  \/ (owned_in O [(ni, ni + zlen inb)]
      /\ disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) ni (zlen inb))
  \/ (bv_unsigned sp <= ni /\ ni + zlen inb <= USTACK_TOP - 10 /\ acc asegs m ni (zlen inb)).

(** From plain's [in_place], given the stack facts for its third case. *)
Lemma in_placeA_of : forall O sp S ni d inb m, in_place O sp S ni d inb ->
  (inb <> [] -> bv_unsigned sp <= ni -> ni + zlen inb < 2 ^ 63 ->
   ni + zlen inb <= USTACK_TOP - 10 /\ acc asegs m ni (zlen inb)) ->
  in_placeA O sp S ni d inb m.
Proof.
  intros O sp S ni d inb m [H|[H|[H1 H2]]] X; [left; exact H| right; left; exact H|].
  destruct inb as [|b inb']; [left; reflexivity|]. right; right.
  destruct (X ltac:(discriminate) H1 H2) as [Y W]. split; [exact H1|]. split; [exact Y| exact W].
Qed.

(** deflate(strm, flush): [GzDeflCalls.deflate_spec]'s text, with [dhome]; its caller buffer is the input. *)
Definition deflate_cspecA : Prop :=
  forall (O : list (ptr * Z)) (S ni no flush : Z) (d : DS) (b : bool) (inb w : list Z) (p1 p2 : list byte)
         (Kx : list (Z * Z)),
  0 <= flush <= Z_BLOCK -> (b = true \/ flush = Z_FINISH) -> 0 < zlen w < 2 ^ 31 -> zlen inb < 2 ^ 31 ->
  (inb = [] \/ ni + zlen inb <= no \/ no + zlen w <= ni) ->
  disj_all ((S, S + ZSTREAM_PUB) :: (no, no + zlen w) :: dstate_fp S d) Kx ->
  owned_in O ((S, S + ZSTREAM_SIZE) :: (no, no + zlen w) :: fp_of addr (dblocks d)) -> dhome O S d ->
  disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) no (zlen w) ->
  car (cpc_of CDeflate) (cstack_of CDeflate) (cfk_of CDeflate) (C * zlen inb + psi d (zlen inb) flush)
    (fun r => let '(d', used, _, _) := r in C * (zlen inb - used) + psi d' (zlen inb - used) flush)
    0 O (ret (gd_deflate gops d inb (zlen w) flush)) [] Kx (fun _ => O)
    (fun _ _ m sp a0 a1 _ _ _ _ _ _ =>
       rw_cells asegs m S (zs_head ni (zlen inb) (d_tin d) no (zlen w) (d_tout d) p1 p2)
       /\ zrd b m S d /\ bytes_at asegs m ni (gz_bytes inb) /\ u8arr asegs m no (gz_bytes w)
       /\ a0 = wz S /\ a1 = gzw flush /\ in_placeA O sp S ni d inb m /\ kx_off O sp Kx)
    (fun _ _ _ _ => [(ni, zlen inb)])
    (fun r _ m' a0' =>
       let '(d', used, outb, rc) := r in
       a0' = gzw rc /\ in_int rc /\ 0 <= used <= zlen inb /\ zlen outb <= zlen w /\ dblocks d' = dblocks d
       /\ (exists p1' p2', rw_cells asegs m' S (zs_head (ni + used) (zlen inb - used) (d_tin d')
                                                        (no + zlen outb) (zlen w - zlen outb) (d_tout d') p1' p2'))
       /\ u8arr asegs m' no (gz_bytes (lput w 0 outb))
       /\ exists b', zrd b' m' S d'
                     /\ (flush <> Z_FINISH -> b = true -> b' = true)
                     /\ (b' = false -> (b = true \/ inb = []) -> used = zlen inb)
                     /\ (rc = Z_OK \/ rc = Z_STREAM_END \/ rc = Z_BUF_ERROR)
                     /\ ((rc = Z_OK \/ rc = Z_STREAM_END) -> zlen outb < zlen w -> used = zlen inb)
                     /\ (rc = Z_BUF_ERROR -> b = true -> inb = [])).

Definition dreset_cspecA : Prop :=
  forall (O : list (ptr * Z)) (S ni ai ti no ao to : Z) (d : DS) (b : bool) (p1 p2 : list byte) (Kx : list (Z * Z)),
  disj_all ((S, S + ZSTREAM_PUB) :: dstate_fp S d) Kx ->
  owned_in O ((S, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) -> dhome O S d ->
  car (cpc_of CDeflateReset) (cstack_of CDeflateReset) (cfk_of CDeflateReset) (C * phi d + KR) (fun d' => C * phi d')
    0 O (ret (gd_reset gops d)) [] Kx (fun _ => O)
    (fun _ _ m sp a0 _ _ _ _ _ _ _ =>
       rw_cells asegs m S (zs_head ni ai ti no ao to p1 p2) /\ ti = d_tin d /\ to = d_tout d
       /\ zrd b m S d /\ a0 = wz S /\ kx_off O sp Kx)
    (fun _ _ _ _ => [])
    (fun d' _ m' a0' =>
       a0' = gzw Z_OK /\ dblocks d' = dblocks d /\ d_tin d' = 0 /\ d_tout d' = 0
       /\ (exists p1' p2', rw_cells asegs m' S (zs_head ni ai 0 no ao 0 p1' p2'))
       /\ zrd true m' S d').

Definition dparams_cspecA : Prop :=
  forall (O : list (ptr * Z)) (S ni no level strategy : Z) (d : DS) (b : bool) (w : list Z) (p1 p2 : list byte)
         (Kx : list (Z * Z)),
  in_int level -> in_int strategy -> 0 <= ni <= 2 ^ 64 -> 0 <= zlen w < 2 ^ 31 ->
  disj_all ((S, S + ZSTREAM_PUB) :: (no, no + zlen w) :: dstate_fp S d) Kx ->
  owned_in O ((S, S + ZSTREAM_SIZE) :: (no, no + zlen w) :: fp_of addr (dblocks d)) -> dhome O S d ->
  disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) no (zlen w) ->
  car (cpc_of CDeflateParams) (cstack_of CDeflateParams) (cfk_of CDeflateParams) (C * phi d + KP)
    (fun r => let '(d', _, _) := r in C * phi d')
    0 O (ret (gd_params gops d (zlen w) level strategy)) [] Kx (fun _ => O)
    (fun _ _ m sp a0 a1 a2 _ _ _ _ _ =>
       rw_cells asegs m S (zs_head ni 0 (d_tin d) no (zlen w) (d_tout d) p1 p2)
       /\ zrd b m S d /\ u8arr asegs m no (gz_bytes w)
       /\ a0 = wz S /\ a1 = gzw level /\ a2 = gzw strategy /\ kx_off O sp Kx)
    (fun _ _ _ _ => [])
    (fun r _ m' a0' =>
       let '(d', outb, rc) := r in
       a0' = gzw rc /\ in_int rc /\ zlen outb <= zlen w /\ dblocks d' = dblocks d
       /\ (exists p1' p2', rw_cells asegs m' S (zs_head ni 0 (d_tin d') (no + zlen outb) (zlen w - zlen outb)
                                                        (d_tout d') p1' p2'))
       /\ u8arr asegs m' no (gz_bytes (lput w 0 outb)) /\ exists b', zrd b' m' S d' /\ (b = true -> b' = true)).

(** deflateInit2_(strm, level, Z_DEFLATED, 31, 8, strategy, "1.3.1", 112): [GzDeflCalls.dinit2_spec]'s text, with
    the version string at the ASan image's address [GZDA_ZVERSION]; success leaves its five blocks live, and the
    fresh stream's [phi] is at most [PHI0].  No caller buffer (the version string is a static the callee reads by
    its own facts).  zlib 1.4: the stream is 8-aligned, not 16:
    1.4's gz_init passes state + 136 (0x8a8c4 add s5,s0,136; 1.3.1: + 128), and deflateInit2_'s walk needs only
    [strm_okG]'s [S mod 8 = 0] (GzWA/WA_DInit2c). *)
Definition dinit2_cspecA : Prop :=
  forall (O : list (ptr * Z)) (S ni ai ti no ao to level strategy : Z) (p1 p2 : list byte)
         (jmsg jstate : word) (jrest : list byte) (Kx : list (Z * Z)),
  in_int level -> in_int strategy -> 0 < S -> S mod 8 = 0 -> disj_all [(S, S + ZSTREAM_SIZE)] Kx ->
  owned_in O [(S, S + ZSTREAM_SIZE)] ->
  (exists q n, In (q, n) O /\ addr q <= S /\ S + ZSTREAM_SIZE <= addr q + n /\ addr q mod 8 = 0 /\ n mod 8 = 0) ->
  (length O <= 7)%nat ->
  call (cpc_of CDeflateInit2_) (cstack_of CDeflateInit2_) (cfk_of CDeflateInit2_) CRD 5 O (gd_init2 gops level strategy)
    [] Kx (fun r => match r with inl d => O ++ dblocks d | inr _ => O end)
    (fun _ _ m sp a0 a1 a2 a3 a4 a5 a6 a7 =>
       rw_cells asegs m S (zs_head ni ai ti no ao to p1 p2
                           ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest])
       /\ a0 = wz S /\ a1 = gzw level /\ a2 = wz 8 /\ a3 = wz 31 /\ a4 = wz 8 /\ a5 = gzw strategy
       /\ a6 = wz GZDA_ZVERSION /\ a7 = wz ZSTREAM_SIZE /\ kx_off O sp Kx)
    (fun _ _ _ _ => [])
    (fun r _ m' a0' =>
       match r with
       | inl d =>
           a0' = gzw Z_OK /\ d_tin d = 0 /\ d_tout d = 0
           /\ (exists p1' p2', rw_cells asegs m' S (zs_head ni ai 0 no ao 0 p1' p2'))
           /\ zrd true m' S d
           /\ ivs_disjoint (fp_of addr (dblocks d))
           /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (dblocks d))
           /\ Forall (fun iv => Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv) (fp_of addr O))
                     (fp_of addr (dblocks d))
           /\ phi d <= PHI0
       | inr rc =>
           a0' = gzw rc /\ rc <> Z_OK /\ in_int rc
           /\ rw_cells asegs m' S (zs_head ni ai ti no ao to p1 p2)
           /\ (exists j, rw_cells asegs m' (S + ZSTREAM_PUB) [CB 64 j])
       end).

(** deflateEnd(strm): [GzDeflCalls.dend_spec]'s text, in GzIA.IA_Calls.iend_specA's shape (the premises its instance
    proof takes: the blocks apart from the stream and positive, the stream 8-aligned; the kept intervals off what
    the call owns before it); the stream's blocks freed, no credit (free costs none), no caller buffer. *)
Definition dend_cspecA : Prop :=
  forall (O : list (ptr * Z)) (S ni ai ti no ao to : Z) (d : DS) (b : bool) (p1 p2 : list byte) (Kx : list (Z * Z)),
  disj_all (dstate_fp S d) Kx -> owned_in O [(S, S + ZSTREAM_SIZE)] ->
  Forall (fun iv => S + ZSTREAM_SIZE <= fst iv \/ snd iv <= S) (fp_of addr (dblocks d)) ->
  0 < S -> S mod 8 = 0 -> Forall (fun iv => 0 < fst iv) (fp_of addr (dblocks d)) ->
  call (cpc_of CDeflateEnd) (cstack_of CDeflateEnd) (cfk_of CDeflateEnd) 0 0 (O ++ dblocks d) (gd_end gops d) []
    Kx (fun _ => O)
    (fun _ _ m sp a0 _ _ _ _ _ _ _ =>
       rw_cells asegs m S (zs_head ni ai ti no ao to p1 p2) /\ zrd b m S d /\ a0 = wz S
       /\ kx_off (O ++ dblocks d) sp Kx)
    (fun _ _ _ _ => [])
    (fun rc _ m' a0' =>
       a0' = gzw rc /\ rw_cells asegs m' S (zs_head ni ai ti no ao to p1 p2)
       /\ (exists j, rw_cells asegs m' (S + ZSTREAM_PUB) [CB 64 j])).

End DeflCallsA.
