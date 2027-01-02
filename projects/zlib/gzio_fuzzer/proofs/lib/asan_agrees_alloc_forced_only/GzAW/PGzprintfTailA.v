(* SPDX-License-Identifier: MIT *)
(** * GzAW.PGzprintfTailA — zlib 1.4's gz_vacate(state) on gzio's ASan image

    At 1.3.1 this file held gzvprintf's tail ([vp_tail_okA]: the first half compressed, the rest
    moved down).  1.4's gzvprintf has no such tail: it vacates the second half of [in] before formatting (inline) and
    after it by a CALL of gz_vacate (patched ASan link 0x8abfc .. 0x8add4; a
    80-byte frame saving ra and s0-s7).  This file states gz_vacate's contract on the ASan image and proves it;
    GzAW/PGzprintfA's [gzvprintf_okA] takes it as a hypothesis (as it took the 1.3.1 tail).

    gz_vacate (gzwrite.c 1.4 l.393-411): if the pending input reaches into the second half of [in]
    ([next_in != NULL] and [next_in + avail_in > in + size]), gz_comp(state, Z_NO_FLUSH); then [next_in = in] when
    nothing is left (else memmove the rest down; the flag: the second half still occupied).  gz_comp's contract
    leaves nothing pending ([gz_comp_stmt2A]'s [s_ain = 0]), so the memmove arm does not arise and the flag is
    false.
    - [gv_w1n] / [gv_w1c]: the entry and the tests, to the exit (nothing to vacate) or to gz_comp's entry;
    - [gv_w2]: gz_comp's return, nothing left: [next_in = in];
    - [gv_exit]: the exit (0 in a0, the frame popped) with the contract's post;
    - [gz_vacate_stmtA], [gz_vacate_okA]: the contract (plain [gz_vacate_stmt] in the ASan refund form:
      input pending at entry, the flag false, gz_comp's N credit with the refund, ERRNO_IV and errno's cell) and
      its proof from gz_comp's [gz_comp_stmt2A]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzWrite GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzCall GzZFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import ImplMA GzContractsA GzKeepA KitA WalkA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import GzLibContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAS Require Import GzLeafA GzWalkAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAW Require Import KitAW GzCreditA GzSzA GzWriteContractsA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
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

(** gz_vacate's entry, gz_comp's entry and its return, the exit ([li a0,0], then the epilogue). *)
Definition GV : Z := 0x8ab9c.
Definition GV_GC : Z := 0x8b090.
Definition GV_GR : Z := 0x8ac48.
Definition GV_Z0 : Z := 0x8acb0.

(** gz_vacate's frame from its sp: 8 unused bytes, then s7 down to s0, then ra. *)
Definition gv_frame (j0 : list byte) (s0 s1 s2 s3 s4 s5 s6 s7 ra : word) : list cell :=
  [CB 8 j0; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** lwu of a word holding a value below 2^32 (GzAW/PGzputcA's [gpc_zx32]). *)
Lemma gv_zx32 : forall v, 0 <= v < 2 ^ 32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof.
  intros v Hv. unfold zx32. rewrite unsigned_lit_wrap. rewrite (Z.mod_small v) by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.

Section Walks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (A : Z) (have pos mode fd path want direct how start eof past level strategy reset skip seek err msg : Z).
Variables (pad0 pad1 : list byte) (ti to : Z) (zp1 zp2 : list byte).

Local Notation head nxt size inp outp :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek err msg
           pad0 pad1).

Hypothesis HA0 : 0 < A.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAh : A + 248 < 2 ^ 47.

(** The registers after the tests: s0 = &next_in, s1 = &avail_in, s2 = &size, s3 = &in; s5, s4, s6, s7 their
    shadows. *)
Local Notation vregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 :=
  (mkR rr (wz (usp + -80)) gp tp t0 t1 t2 (wz (A + 136)) (wz (A + 144)) a0 a1 a2 a3 a4 a5 a6 a7
       (wz (A + 40)) (wz (A + 48)) (wz ((A + 144) ≫ 3 + SHB)) (wz ((A + 136) ≫ 3 + SHB)) (wz ((A + 40) ≫ 3 + SHB))
       (wz ((A + 48) ≫ 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6).

(** From the entry, input pending and within the first half ([next_in + avail_in <= in + size]): the frame, the
    tests, to the exit. *)
Lemma gv_w1n : forall (Σ : rts RT) (usp lo nxt size inp outp ni ai no ao : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk asegs m lo usp -> lo <= usp - 80 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  client_consts m -> rw_cells asegs m A (head nxt size inp outp) ->
  rw_cells asegs m (A + 136) (zs_head ni ai ti no ao to zp1 zp2) ->
  0 < ni < 2 ^ 63 -> 0 <= ai < 2 ^ 32 -> 0 <= size < 2 ^ 31 -> 0 <= inp < 2 ^ 63 -> ni + ai <= inp + size ->
  mem_inv asegs m ->
  evt asegs (fun ms' => exists (m' : mem) (j0 : list byte) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      ms' = MS (vregs ra usp gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s8 s9 s10 s11 t3' t4' t5' t6')
               F (wz GV_Z0) fc None m' (seg_rom asegs)
      /\ rw_cells asegs m' (usp + -80) (gv_frame j0 s0 s1 s2 s3 s4 s5 s6 s7 ra)
      /\ stk asegs m' lo (usp + -80)
      /\ rw_cells asegs m' A (head nxt size inp outp) /\ rw_cells asegs m' (A + 136) (zs_head ni ai ti no ao to zp1 zp2)
      /\ munch [(usp - 80, usp)] m m' /\ wmono asegs m m' /\ mem_inv asegs m')
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc GV m).
Proof.
  intros until m. intros HA LOW IN ST LO SPH LOS HAlo CC GH ZP Hni Hai Hsz Hinp Hle MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GV, GV_Z0, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gz_head in GH. unfold zs_head in ZP.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 80, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 80, usp)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 80%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 80 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 10 lstep.
  do 8 zstep. first [if_lit | br K0].
  do 2 zstep. brf K1; [exfalso; clear - K1 Hni; Z.div_mod_to_equations; lia|].
  do 5 zstep. first [if_lit | br K2].
  do 5 zstep. first [if_lit | br K3].
  zstep. rewrite (gv_zx32 ai) by lia.
  do 6 zstep. first [if_lit | br K4].
  zstep. rewrite (gv_zx32 size) by lia.
  do 3 zstep.
  brf K5; [| exfalso; clear - K5 Hni Hai Hsz Hinp Hle; Z.div_mod_to_equations; lia].
  apply evt_done. do 17 eexists. split; [reflexivity|].
  split; [unfold gv_frame; exact FR|]. split; [exact ST|]. split; [exact GH|]. split; [exact ZP|].
  split; [first [exact MU | replace (usp - 80) with (usp + -80) by lia; exact MU]|]. split; [exact WM| exact MI].
Qed.

(** From the entry, the input past the first half ([in + size < next_in + avail_in]): the frame, the tests, to
    gz_comp(state, Z_NO_FLUSH), its return at [GV_GR]. *)
Lemma gv_w1c : forall (Σ : rts RT) (usp lo nxt size inp outp ni ai no ao : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk asegs m lo usp -> lo <= usp - 80 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  client_consts m -> rw_cells asegs m A (head nxt size inp outp) ->
  rw_cells asegs m (A + 136) (zs_head ni ai ti no ao to zp1 zp2) ->
  0 < ni < 2 ^ 63 -> 0 <= ai < 2 ^ 32 -> 0 <= size < 2 ^ 31 -> 0 <= inp < 2 ^ 63 -> inp + size < ni + ai ->
  mem_inv asegs m ->
  evt asegs (fun ms' => exists (m' : mem) (j0 : list byte) (t0' t1' t2' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      ms' = MS (vregs (wz GV_GR) usp gp tp t0' t1' t2' (wz A) (wz 0) a2' a3' a4' a5' a6' a7' s8 s9 s10 s11 t3' t4' t5' t6')
               F (wz GV_GC) fc None m' (seg_rom asegs)
      /\ rw_cells asegs m' (usp + -80) (gv_frame j0 s0 s1 s2 s3 s4 s5 s6 s7 ra)
      /\ stk asegs m' lo (usp + -80)
      /\ rw_cells asegs m' A (head nxt size inp outp) /\ rw_cells asegs m' (A + 136) (zs_head ni ai ti no ao to zp1 zp2)
      /\ munch [(usp - 80, usp)] m m' /\ wmono asegs m m' /\ mem_inv asegs m')
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc GV m).
Proof.
  intros until m. intros HA LOW IN ST LO SPH LOS HAlo CC GH ZP Hni Hai Hsz Hinp Hlt MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GV, GV_GC, GV_GR, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gz_head in GH. unfold zs_head in ZP.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 80, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 80, usp)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 80%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 80 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 10 lstep.
  do 8 zstep. first [if_lit | br K0].
  do 2 zstep. brf K1; [exfalso; clear - K1 Hni; Z.div_mod_to_equations; lia|].
  do 5 zstep. first [if_lit | br K2].
  do 5 zstep. first [if_lit | br K3].
  zstep. rewrite (gv_zx32 ai) by lia.
  do 6 zstep. first [if_lit | br K4].
  zstep. rewrite (gv_zx32 size) by lia.
  do 3 zstep.
  brf K5; [exfalso; clear - K5 Hni Hai Hsz Hinp Hlt; Z.div_mod_to_equations; lia|].
  do 2 zstep.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [unfold gv_frame; exact FR|]. split; [exact ST|]. split; [exact GH|]. split; [exact ZP|].
  split; [first [exact MU | replace (usp - 80) with (usp + -80) by lia; exact MU]|]. split; [exact WM| exact MI].
Qed.

(** gz_comp returned, nothing left ([avail_in = 0]): [next_in = in]; to the exit. *)
Lemma gv_w2 : forall (Σ : rts RT) (usp lo nxt size inp outp ni no ao : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m A (head nxt size inp outp) -> rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to zp1 zp2) ->
  mem_inv asegs m ->
  evt asegs (fun ms' => exists (m' : mem) (a0' a1' a2' t0' t1' t2' t3' t4' t5' t6' : word),
      ms' = MS (vregs (wz GV_GR) usp gp tp t0' t1' t2' a0' a1' a2' a3 a4 a5 a6 a7 s8 s9 s10 s11 t3' t4' t5' t6')
               F (wz GV_Z0) fc None m' (seg_rom asegs)
      /\ rw_cells asegs m' A (head nxt size inp outp)
      /\ rw_cells asegs m' (A + 136) (zs_head inp 0 ti no ao to zp1 zp2)
      /\ munch [(A + 136, A + 144)] m m' /\ wmono asegs m m' /\ mem_inv asegs m')
    (MS (vregs (wz GV_GR) usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GV_GR) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN GH ZP MI.
  unfold GV_GR, GV_Z0 in *. unfold gz_head in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(A + 136, A + 144)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A + 136, A + 144)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  do 2 zstep. first [if_lit | br K0].
  do 2 zstep. first [if_lit | br K1].
  zstep. rewrite ?gv_zx32 by lia.
  do 2 zstep. first [if_lit | if_true].
  do 2 zstep. first [if_lit | br K2].
  ls.
  apply evt_done. do 11 eexists. split; [reflexivity|].
  split; [exact GH|]. split; [exact ZP|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

End Walks.

(** 1.4's last [gz_fields] clause for a write handle whose input lies at the start of [in]. *)
Lemma gv_f9 : forall {ptr DS IS : Type} (g2 : gzst ptr DS IS) (inp : Z), s_src (g_strm g2) = SrcIn 0 ->
  g_size g2 <> 0 -> 0 <= zlen (b_data (g_in g2)) ->
  g_mode g2 = GZ_WRITE ->
    (g_size g2 <> 0 ->
       match s_src (g_strm g2) with
       | SrcIn off => (inp = inp + off /\ 0 <= off <= zlen (b_data (g_in g2)))
                      \/ (inp = 0 /\ off = 0 /\ s_ain (g_strm g2) = 0)
       | SrcUser _ _ => True
       end)
    /\ (g_size g2 = 0 -> s_src (g_strm g2) = SrcIn 0 /\ s_ain (g_strm g2) = 0).
Proof.
  intros ptr DS IS g2 inp Es Hs Hz _. split; [| intros E; exfalso; exact (Hs E)]. intros _. rewrite Es. left.
  split; lia.
Qed.

(** The fields' C ranges do not read the input's source (GzAW/PGzwriteA's [zw_ok_src]). *)
Lemma gv_ok_src : forall {ptr DS IS : Type} (g : gzst ptr DS IS) v, gz_ok g -> gz_ok (set_src v g).
Proof. intros ptr DS IS g v H. unfold gz_ok in *. destruct g; cbn in *. exact H. Qed.

Section Vacate.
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
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable gfuel : nat.
Variable pc_of : gz_fn -> Z.
Hypothesis Hpcc : pc_of FGz_comp = GV_GC.
Variable stack_of : gz_fn -> Z.
(** gz_vacate is not a [gz_fn]: its stack budget is explicit (the instance supplies it, gz_comp's below it). *)
Variable vac_stk : Z.
Hypothesis Hstk_rt : 80 + RT_STACK <= vac_stk.
Hypothesis Hstk_c : 80 + stack_of FGz_comp <= vac_stk.
Variable wr_ok : St -> Z -> Prop.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variable fk_of : gz_fn -> nat.
Variables (C KC : Z) (phi : DS -> Z).
Hypothesis Hcomp2 : gz_comp_stmt2A gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                      env frame cl_live cl_frames wr_ok RT nstep fk_of C KC phi.
(** The owned blocks are 8-aligned (ASan's allocator gives 16; PGzgetcOkA's [Halign]). *)
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzf := (GzContracts.gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation at_file := (GzContracts.at_file asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** gz_vacate's result relation: the flag false (0 in a0), the handle at [file], what an internal write call gives
    back, and the handle unchanged (the input within the first half) or with nothing pending and [next_in = in]. *)
Definition gv_R (g : G) (file : Z) : G * bool -> St -> mem -> word -> Prop :=
  fun r s' m' a0' =>
    a0' = wz 0 /\ snd r = false /\ gzf s' m' file (Some (fst r))
    /\ fresh_ok (fst r) /\ msg_ok (fst r) /\ out_ok (fst r) /\ w_back g (fst r)
    /\ gz_used (fst r) = gz_used g /\ g_size (fst r) = g_size g
    /\ x_pos (g_x (fst r)) = x_pos (g_x g) /\ g_direct (fst r) = g_direct g
    /\ ((fst r = g /\ in_off g + s_ain (g_strm g) <= g_size g)
        \/ (s_ain (g_strm (fst r)) = 0 /\ s_src (g_strm (fst r)) = SrcIn 0))
    /\ errno_cellA m'.

(** input pending at
    entry (gzvprintf's second vacate, after [avail_in += len]); at gz_comp's N credit with the refund (equal when
    nothing is vacated: input is pending, so [cr_compN] is the potential); no live chunk; errno's cell as gz_comp. *)
Definition gz_vacate_stmtA : Prop :=
  forall (g : G) (file : Z),
  g_mode g = GZ_WRITE -> g_size g <> 0 -> s_ain (g_strm g) <> 0 -> s_ain (g_strm g) < 2 ^ 31 ->
  fresh_ok g -> msg_ok g -> out_ok g -> src_ok g ->
  call_contract_Ar addr env frame cl_live cl_frames RT nstep GV vac_stk (fk_of FGz_comp)
    (cr_compN C KC phi g) (fun r => cr_backN C KC phi (fst r)) 0
    (owned (Some g)) (gz_vacate gops gfuel g) ERRNO_IV [] (fun r => owned (Some (fst r)))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => at_file (Some g) file s m a0 /\ wr_ok s (g_fd g) /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (gv_R g file).

(** gz_vacate's post at runtime state [Σ'] (the call's [gz_post] and [rt_after_f]). *)
Definition gv_post (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) (g : G) (file : Z) (r : G * bool) (s' : St) : machine_state -> Prop :=
  fun ms' => gz_post asegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               c s m lo ERRNO_IV [] (fun r0 : G * bool => owned (Some (fst r0))) (gv_R g file) r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms').

(** The exit at [GV_Z0] (0 in a0; ra, s0..s7 back; the frame popped; the return), at runtime state [Σ'] from
    memory [m2], whose frame cells are the entry's (GzAW/PGzprintfA's [vp_exit] form). *)
Lemma gv_exit : forall (g : G) (file : Z) (r : G * bool) (Σ' : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s s2' : St) (m m2 : mem) (lo : Z)
    (r0 t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (j0 : list byte),
  env c s m (owned (Some g)) sp tp lo ->
  env c s2' m2 (owned (Some (fst r))) (wz (bv_unsigned sp + -80)) tp lo -> tp = wz TP_A ->
  Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ')) (owned (Some (fst r))) ->
  incl (cl_live c) (rt_live RT Σ') -> incl (cl_frames c) (rt_frames RT Σ') ->
  (length (rt_live RT Σ') <= length (cl_live c) + length (owned (Some (fst r))))%nat ->
  frame c s s2' m m2 sp ERRNO_IV ->
  rw_cells asegs m2 (bv_unsigned sp + -80) (gv_frame j0 s0 s1 s2 s3 s4 s5 s6 s7 ra) ->
  ART RT Σ' m2 -> mem_inv asegs m2 -> stk asegs m2 lo (bv_unsigned sp + -80) ->
  gv_R g file r s2' m2 (wz 0) ->
  frm0 fc -> lo + 80 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  evt asegs (gv_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g file r s2')
    (MS (mkR r0 (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7
             s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GV_Z0) fc None m2 (seg_rom asegs)).
Proof.
  intros g file r Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s2' m m2 lo r0 t0 t1 t2 x0 x1 a0 a1 a2 a3 a4
         a5 a6 a7 x2 x3 x4 x5 x6 x7 t3 t4 t5 t6 F fc j0 Henv0 Henv2 Htp Hlive Hcl Hcf Hbd Hfr FR HART
         Hmi Hstk HR Hfc Hlo Hsp63.
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & Lpop & _).
  pose proof Hstk as (Hlo0 & _ & _).
  assert (Hs80 : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; lia).
  unfold gv_frame in FR.
  pose proof (stk_of_rw_cells asegs _ _ _ FR) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 80) with 80 in Hsfr. replace (bv_unsigned sp + -80 + 80) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ HR) as KR. clear HR.
  pose proof (keep_intro _ Henv2) as Kenv2. clear Henv2.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hstk) as Kstk. clear Hstk.
  unfold GV_Z0.
  do 12 zstep.
  unfold keep in Ksfr, KR, Kenv2, KART, Kstk.
  apply evt_done. split.
  - unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [split; [eapply (Lpop c s2' m2 _ sp _ tp lo s m _ Kenv2 Henv0); [rewrite Hs80; lia| rewrite Hs80; exact Ksfr]
                   | split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact Hfr|]. split; [apply keeps_nil| exact KR].
  - split; [exact KART|]. split; [exact Hmi|].
    apply (stk_merge asegs m2 lo (bv_unsigned sp + -80) (bv_unsigned sp)); [exact Kstk| exact Ksfr| lia].
Qed.

Theorem gz_vacate_okA : gz_vacate_stmtA.
Proof.
  unfold gz_vacate_stmtA, call_contract_Ar. intros g file Hmw Hsz Hain0 Hain31 Hfresh Hmsg Hout Hsrc.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv ([Hf Ha0] & Hwok & Hec) _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  subst a0.
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  assert (HTPl : TP_A < lo) by (unfold TP_A, SEGTOP_A, STACK_WIN in *; lia).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (ESP : sp = wz (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; lia).
  assert (E16 : (bv_unsigned sp + -80) mod 16 = 0).
  { replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia. rewrite Z.mod_add by lia. exact Hsp. }
  pose proof Hf as Hfc0. destruct Hfc0 as [[Hfile Hrel] Hok]. cbn in Hfile. subst file.
  destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  assert (INA : In (addr (g_self g), 248) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (af_live_range RT AF Σ m _ _ HART INA) as (HAp0 & HAe & HAseg).
  pose proof (af_sp0_win RT AF Σ m HART) as SPW.
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|iv0 l0 HA8 _]. cbn [fst] in HA8.
  assert (HAlo : addr (g_self g) + 248 <= lo) by (clear - HAe Hsp0; lia).
  assert (HAh : addr (g_self g) + 248 < 2 ^ 47) by (clear - HAlo Hlo Hstk_rt Htop; unfold USTACK_TOP in *; lia).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfld & Hmem & Hz & Hdisj & Hrng).
  unfold GZ_OFF_STRM in Hzs.
  destruct (Hsrc Hain0) as [off Eoff].
  pose proof Hfld as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9).
  destruct (Q1 Hsz) as (pin & Epin & Einp).
  pose proof (Q7 Hain0) as Eni. rewrite Eoff in Eni.
  pose proof Hmem as (Hinm & _ & Hus & _). specialize (Hus Hain0). rewrite Eoff in Hus.
  assert (Hdl : zlen (b_data (g_in g)) = 2 * g_size g) by (rewrite (Hinlen Hsz), Hmw; reflexivity).
  assert (Hinr : 0 < inp /\ inp + 2 * g_size g < 2 ^ 63).
  { pose proof Hrng as R. unfold gz_fp, gz_allocs, fp_of in R. rewrite (zf_owned_split _ _ g pin Hsz Epin) in R.
    cbn [map fst snd] in R. apply Forall_inv_tail in R. apply Forall_inv in R. cbn [fst snd] in R.
    rewrite <- Einp, Hdl in R. lia. }
  assert (Eio : in_off g = off) by (unfold in_off; rewrite Eoff; reflexivity).
  (* the frame: what gz_vacate's stores keep *)
  assert (FRM : forall m1 : mem, munch [(bv_unsigned sp - 80, bv_unsigned sp)] m m1 -> wmono asegs m m1 ->
                mem_inv asegs m1 ->
                ART RT Σ m1 /\ env c s m1 (owned (Some g)) (wz (bv_unsigned sp + -80)) tp lo
                /\ frame c s s m m1 sp ERRNO_IV /\ errno_cellA m1 /\ gzf s m1 (addr (g_self g)) (Some g)).
  { intros m1 MU1 WM1 MI1.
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
    split; [exact ART1|].
    split; [exact (Lpush c s m m1 (owned (Some g)) sp (wz (bv_unsigned sp + -80)) tp lo Henv0 ltac:(rewrite Esp; lia)
                     MUo WM1 MI1)|].
    destruct (Lown c s m m1 (owned (Some g)) sp tp lo Henv0 MUo WM1 MI1) as [_ Hfr0].
    split; [exact (Lmono c s s m m1 sp sp [] ERRNO_IV Hfr0 (Z.le_refl _) (fun _ _ => I))|].
    split.
    { apply (errno_munch m m1 _ Hec MU1 WM1). cbn [disjoint_from]. split; [| exact I]. unfold TP_A in *. lia. }
    exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m1 _ g Hf Hsrc Hk0). }
  unfold gz_vacate. rewrite Eio.
  destruct (Z.leb_spec (off + s_ain (g_strm g)) (g_size g)) as [Hle|Hgt]; cbv iota.
  - (* the input within the first half: nothing to vacate *)
    rewrite gret_mret.
    apply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
             (fun ms => exists (m1 : mem) (j0 : list byte) (r0 t0' t1' t2' x0 x1 b0 b1 b2 b3 b4 b5 b6 b7 x2 x3 x4 x5 x6 x7
                               t3' t4' t5' t6' : word),
                ms = MS (mkR r0 (wz (bv_unsigned sp + -80)) gp tp t0' t1' t2' x0 x1 b0 b1 b2 b3 b4 b5 b6 b7 x2 x3 x4 x5 x6
                             x7 s8 s9 s10 s11 t3' t4' t5' t6') F (wz GV_Z0) fc None m1 (seg_rom asegs)
                /\ rw_cells asegs m1 (bv_unsigned sp + -80) (gv_frame j0 s0 s1 s2 s3 s4 s5 s6 s7 ra)
                /\ stk asegs m1 lo (bv_unsigned sp + -80)
                /\ munch [(bv_unsigned sp - 80, bv_unsigned sp)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1)
             cf Hms HAp).
    { intros ms <-.
      eapply (evt_eq asegs);
        [| eapply (evt_mono asegs);
             [ eapply (gv_w1n RT AF (addr (g_self g))) with (usp := bv_unsigned sp) (lo := lo) (ni := ni)
                 (ai := s_ain (g_strm g));
                 [exact HAp0| exact HA8| exact HAh| exact HART| exact Hsp0| exact INA
                 | exact Hst| lia| exact Htop| ul| exact HAlo
                 | exact (af_client_consts RT AF Σ m HART)| exact Hhead| exact Hzs| lia| lia| lia| lia| lia
                 | exact MI]
             | intros ms' (m1 & j0 & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & -> & FR1
                           & ST1 & _ & _ & MU1 & WM1 & MI1);
               do 26 eexists; split; [reflexivity|]; split; [exact FR1|]; split; [exact ST1|]; split; [exact MU1|];
               split; [exact WM1| exact MI1] ] ].
      rewrite <- ESP. reflexivity. }
    intros c2 HA2x. destruct (ASTA_unpack RT Σ _ _ c2 HA2x) as (ms2 & HP2 & HA2). clear HA2x.
    destruct HP2 as (m1 & j0 & r0 & u0 & u1 & u2 & x0 & x1 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x2 & x3 & x4 & x5 & x6
                     & x7 & u3 & u4 & u5 & u6 & -> & FR1 & ST1 & MU1 & WM1 & MI1).
    destruct (FRM m1 MU1 WM1 MI1) as (ART1 & Henv1 & HfrE & Hec1 & Hf1).
    apply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc (cfg_model cf) _
             (gv_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g (addr (g_self g)) (g, false) s)
             c2 Hms HA2).
    + intros ms <-.
      apply (gv_exit g (addr (g_self g)) (g, false) Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s m m1 lo
               r0 u0 u1 u2 x0 x1 b0 b1 b2 b3 b4 b5 b6 b7 x2 x3 x4 x5 x6 x7 u3 u4 u5 u6 F fc j0 Henv0 Henv1 Htp Hlive Hcl
               Hcf Hbd HfrE FR1 ART1 MI1 ST1); [| exact Hfc| lia| exact Hsp63].
      unfold gv_R. cbn [fst snd]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hf1|].
      split; [exact Hfresh|]. split; [exact Hmsg|]. split; [exact Hout|].
      split; [split; [reflexivity| split; [reflexivity| split; [intros Hq1 Hq2; exact (conj Hq1 Hq2)| split; intros Hq; exact Hq]]]|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [left; split; [reflexivity| rewrite Eio; exact Hle]| exact Hec1].
    + intros c' Hun. destruct (asta_unpin RT Σ PMc _ _ c' Hun) as [HA' _].
      exists Σ. split; [exact (asta_true RT Σ PMc _ c' HA')| split; [reflexivity|]].
      split; [cbn [fst]; unfold cr_compN, cr_backN, gz_ind; rewrite (proj2 (Z.eqb_neq _ 0) Hain0); cbv iota; lia|].
      split; [reflexivity| split; [reflexivity| split; [lia| exact (live_keep_refl _ _ _)]]].
  - (* the input past the first half: gz_comp(state, Z_NO_FLUSH), then next_in = in *)
    apply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
             (fun ms => exists (m1 : mem) (j0 : list byte) (t0' t1' t2' b2 b3 b4 b5 b6 b7 t3' t4' t5' t6' : word),
                ms = entry_st (wz GV_GR) (wz (bv_unsigned sp + -80)) gp tp t0' t1' t2' (wz (addr (g_self g) + 136))
                       (wz (addr (g_self g) + 144)) (wz (addr (g_self g))) (wz 0) b2 b3 b4 b5 b6 b7
                       (wz (addr (g_self g) + 40)) (wz (addr (g_self g) + 48))
                       (wz ((addr (g_self g) + 144) ≫ 3 + SHB)) (wz ((addr (g_self g) + 136) ≫ 3 + SHB))
                       (wz ((addr (g_self g) + 40) ≫ 3 + SHB)) (wz ((addr (g_self g) + 48) ≫ 3 + SHB))
                       s8 s9 s10 s11 t3' t4' t5' t6' F fc GV_GC m1
                /\ rw_cells asegs m1 (bv_unsigned sp + -80) (gv_frame j0 s0 s1 s2 s3 s4 s5 s6 s7 ra)
                /\ stk asegs m1 lo (bv_unsigned sp + -80)
                /\ munch [(bv_unsigned sp - 80, bv_unsigned sp)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1)
             cf Hms HAp).
    { intros ms <-.
      eapply (evt_eq asegs);
        [| eapply (evt_mono asegs);
             [ eapply (gv_w1c RT AF (addr (g_self g))) with (usp := bv_unsigned sp) (lo := lo) (ni := ni)
                 (ai := s_ain (g_strm g));
                 [exact HAp0| exact HA8| exact HAh| exact HART| exact Hsp0| exact INA
                 | exact Hst| lia| exact Htop| ul| exact HAlo
                 | exact (af_client_consts RT AF Σ m HART)| exact Hhead| exact Hzs| lia| lia| lia| lia| lia
                 | exact MI]
             | intros ms' (m1 & j0 & u0 & u1 & u2 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & -> & FR1 & ST1 & _
                           & _ & MU1 & WM1 & MI1);
               do 15 eexists; split; [reflexivity|]; split; [exact FR1|]; split; [exact ST1|]; split; [exact MU1|];
               split; [exact WM1| exact MI1] ] ].
      rewrite <- ESP. reflexivity. }
    intros c2 HA2x. destruct (ASTA_unpack RT Σ _ _ c2 HA2x) as (ms2 & HP2 & HA2). clear HA2x.
    destruct HP2 as (m1 & j0 & u0 & u1 & u2 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & -> & FR1 & ST1 & MU1 & WM1
                     & MI1).
    destruct (FRM m1 MU1 WM1 MI1) as (ART1 & Henv1 & HfrE & Hec1 & Hf1).
    pose proof (Hcomp2 g (addr (g_self g)) Z_NO_FLUSH 0) as HCo. rewrite Hpcc in HCo.
    rewrite gbind_mbind.
    eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
    + apply HCo; [unfold Z_BLOCK, Z_NO_FLUSH; lia | exact Hmw | exact Hfresh | exact Hmsg | exact Hout | exact Hain31
                 | exact Hsz].
    + split; [exact Henv1| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]].
    + split; [split; [exact Hf1| reflexivity]|]. split; [rewrite gzw_wz; reflexivity|].
      split; [exact Hwok|].
      split; [| split; [| exact Hec1]].
      * intros bs off' ua Eu Ha. rewrite Eoff in Eu. discriminate.
      * intros bs off' Eu Ha. rewrite Eoff in Eu. discriminate.
    + cbv beta. rewrite Eoff. constructor.
    + rewrite Esp. lia.
    + rewrite Esp. exact E16.
    + exact Hfc.
    + exact (pin_fdfs_only PMc (cfg_model cf) Hfd).
    + exact (pin_mat_stable PMc (cfg_model cf) Hms).
    + exact ART1.
    + split; [rewrite Esp; exact ST1|]. split; [exact Hsp0|].
      split; [rewrite Esp; unfold RT_STACK; lia|]. split; [rewrite Esp; lia|]. rewrite Esp. exact E16.
    + rewrite Esp. lia.
    + exact Hfk.
    + exact Hcr.
    + exact Hlvr.
    + exact HA2.
    + intros [g2 r2] s' cf' (Σ' & HAs2 & Hfr' & Hcr' & Hsp0' & Hvsh' & Hlv' & Hlk'). cbv beta iota.
      cbv beta in Hcr'. cbn [fst] in Hcr'.
      destruct (asta_eq RT Σ' _ _ cf' HAs2) as (ms3 & (Hpost & Haft) & HC3).
      destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                         -> & Hfc2 & (Henv2 & _ & Hlive2 & Hcl2 & Hcf2 & Hbd2) & Hfr2 & Hkp2 & HR2).
      destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Esp in Hstk2. cbn [ms_mem] in HART2, Hmi2, Hstk2.
      destruct HR2 as (((He0 & Hf2) & Hfresh2 & Hmsg2 & Hout2) & Hwb2 & Hused2 & _ & Hsz2 & Hxp2 & _ & Hdir2 & _ & Hs02
                       & Hec2).
      cbn [fst snd] in *.
      replace (ret_pc (wz GV_GR)) with (wz GV_GR) in HC3 by (symmetry; apply ret_pc_even; unfold GV_GR; lia).
      replace (s_ain (g_strm g2) =? 0) with true by (symmetry; apply Z.eqb_eq; exact Hs02).
      cbv iota. rewrite gret_mret.
      (* gz_vacate's frame kept by gz_comp (law_frame_above); the client framed from the entry *)
      assert (FR2 : rw_cells asegs m2 (bv_unsigned sp + -80) (gv_frame j0 s0 s1 s2 s3 s4 s5 s6 s7 ra)).
      { apply (rw_cells_agree_nw asegs m1 m2 _ _ FR1). intros x Hx. eapply Labove; [exact Hfr2| rewrite Esp; lia|].
        unfold ERRNO_IV. cbn [outside]. split; [|exact I]. unfold TP_A in *. lia. }
      assert (Hfr12 : frame c s s' m m2 sp ERRNO_IV).
      { exact (Ltrans _ _ _ _ _ _ _ _ _ HfrE (Lmono _ _ _ _ _ sp _ ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite Esp; lia)
                                              (fun x H => H))). }
      (* gz_comp's handle at the state block *)
      pose proof Hf2 as Hf2c. destruct Hf2c as [[Hfile2 Hrel2] Hok2]. cbn in Hfile2.
      destruct (Hok2 g2 eq_refl) as [Hgok2 _].
      pose proof (Hsz2 Hsz) as Esz2.
      assert (Hsz2n : g_size g2 <> 0) by (rewrite Esz2; exact Hsz).
      destruct Hwb2 as (Emd2 & Efd2 & Hsr2 & Hsi2 & Hsw2).
      assert (Hmw2 : g_mode g2 = GZ_WRITE) by (rewrite Emd2; exact Hmw).
      destruct Hrel2 as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2 & ao2
                         & pad02 & pad12 & p12 & p22 & Hhead2 & Hzs2 & Hfld2 & Hmem2 & Hz2 & Hdisj2 & Hrng2).
      unfold GZ_OFF_STRM in Hzs2. rewrite Hs02 in Hzs2.
      pose proof Hfld2 as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
      destruct (G1 Hsz2n) as (pin2 & Epin2 & Einp2).
      assert (INA2 : In (addr (g_self g), 248) (rt_live RT Σ')).
      { rewrite Forall_forall in Hlive2. pose proof (Hlive2 _ (or_introl eq_refl)) as X. cbn [fst snd] in X.
        rewrite <- Hfile2 in X. exact X. }
      apply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' (fun _ => True) (cfg_model cf') _
               (fun ms => exists (m3 : mem) (r0 t0' t1' t2' x0 x1 b0 b1 b2' b3' b4' b5' b6' b7' x2 x3 x4 x5 x6 x7
                                 t3' t4' t5' t6' : word),
                  ms = MS (mkR r0 (wz (bv_unsigned sp + -80)) gp tp t0' t1' t2' x0 x1 b0 b1 b2' b3' b4' b5' b6' b7' x2 x3
                               x4 x5 x6 x7 s8 s9 s10 s11 t3' t4' t5' t6') F2 (wz GV_Z0) fc2 None m3 (seg_rom asegs)
                  /\ rw_cells asegs m3 (addr (g_self g)) (head_cells addr g2 nxt2 inp2 outp2 start2 skip2 how2 eof2
                                                            past2 rst2 pad02 pad12)
                  /\ rw_cells asegs m3 (addr (g_self g) + 136) (zs_head inp2 0 ti2 no2 ao2 to2 p12 p22)
                  /\ munch [(addr (g_self g) + 136, addr (g_self g) + 144)] m2 m3 /\ wmono asegs m2 m3
                  /\ mem_inv asegs m3)
               cf' mat_stable_true (asta_pin RT Σ' _ _ cf' HC3)).
      { intros ms <-.
        eapply (evt_mono asegs);
          [ eapply (gv_w2 RT AF (addr (g_self g))) with (usp := bv_unsigned sp) (lo := lo);
              [exact HAp0| exact HA8| exact HART2| rewrite Hsp0'; exact Hsp0| exact INA2
              | exact Hhead2| exact Hzs2| exact Hmi2]
          | intros ms' (m3 & w0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & w8 & w9 & -> & GH3 & ZP3 & MU3 & WM3 & MI3);
            do 25 eexists; split; [reflexivity|]; split; [exact GH3|]; split; [exact ZP3|]; split; [exact MU3|];
            split; [exact WM3| exact MI3] ]. }
      intros c4 HA4x. destruct (ASTA_unpack RT Σ' _ _ c4 HA4x) as (ms4 & HP4 & HA4). clear HA4x.
      destruct HP4 as (m3 & r0 & w0 & w1 & w2 & x0 & x1 & b0 & b1 & b2' & b3' & b4' & b5' & b6' & b7' & x2 & x3 & x4 & x5
                       & x6 & x7 & w3 & w4 & w5 & w6 & -> & GH3 & ZP3 & MU3 & WM3 & MI3).
      set (g3 := set_src (SrcIn 0) g2) in *.
      (* the runtime, the frame, the env and errno's cell after the store in the state block *)
      assert (HAe2 : addr (g_self g) + 248 <= lo) by exact HAlo.
      assert (ART3 : ART RT Σ' m3).
      { apply (ART_of_munch RT AF Σ' m2 m3 _ lo HART2 ltac:(rewrite Hsp0'; exact Hsp0) MU3 WM3).
        apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left.
        exists (addr (g_self g)), 248. split; [exact INA2| lia]. }
      assert (FR3 : rw_cells asegs m3 (bv_unsigned sp + -80) (gv_frame j0 s0 s1 s2 s3 s4 s5 s6 s7 ra)).
      { eapply (rw_cells_transport asegs _ m2 m3); [exact FR2| exact MU3| exact WM3|].
        unfold gv_frame. cbn [cells_size csize Nat.add disjoint_from]. split; [lia| exact I]. }
      assert (ST3 : stk asegs m3 lo (bv_unsigned sp + -80))
        by (eapply stk_transport_disjoint; [exact Hstk2| exact MU3| exact WM3| cbn [disjoint_from]; lia]).
      assert (Hec3 : errno_cellA m3).
      { apply (errno_munch m2 m3 _ Hec2 MU3 WM3). cbn [disjoint_from]. split; [| exact I].
        clear - HAseg. unfold TP_A, SEGTOP_A in *. lia. }
      (* the handle with [next_in = in] at the new memory *)
      assert (Hsep_in : addr (g_self g) + 248 <= inp2 \/ inp2 + zlen (b_data (g_in g2)) <= addr (g_self g)).
      { pose proof Hdisj2 as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (zf_owned_split _ _ g2 pin2 Hsz2n Epin2) in D.
        cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
        rewrite <- Hfile2, <- Einp2 in D1. unfold GZ_STATE_SIZE in D1. lia. }
      assert (Hrel3 : GzRel.gz_rel asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m3 (addr (g_self g2)) g3).
      { eapply (gz_rel_zin asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri
                 m2 m3 g2 g3 nxt2 inp2 outp2 start2 skip2 ni2 inp2 no2 ti2 to2 how2 eof2 past2 rst2 ao2 pad02 pad12 p12 p22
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
          split; [lia| exact I].
        - rewrite <- Hfile2. exact GH3.
        - rewrite <- Hfile2. unfold GZ_OFF_STRM. change (s_ain (g_strm g3)) with (s_ain (g_strm g2)). rewrite Hs02.
          exact ZP3.
        - refine (conj G1 (conj G2 (conj G3 (conj G4 (conj G5 (conj G6 (conj _ (conj G8
                    (gv_f9 g3 inp2 eq_refl Hsz2n ltac:(unfold zlen; lia)))))))))).
          intros Hn. exfalso. apply Hn. exact Hs02.
        - pose proof Hmem2 as (Hinm2 & _). change (b_data (g_in g3)) with (b_data (g_in g2)).
          eapply u8arr_transport; [exact (Hinm2 Hsz2n)| exact MU3| exact WM3|].
          unfold gz_bytes. rewrite length_map. cbn [disjoint_from]. unfold zlen in Hsep_in. split; [lia| exact I].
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
      assert (Hf3 : gzf s' m3 (addr (g_self g)) (Some g3)).
      { split; [split; [exact Hfile2| rewrite Hfile2; exact Hrel3]|].
        intros g' E. injection E as <-. split; [apply gv_ok_src; exact Hgok2| split; [exact Hnz| exact Hhi]]. }
      (* the env: the store was in the state block *)
      assert (Hin_b : In (addr (g_self g), addr (g_self g) + 248) (fp_of addr (owned (Some g2)))).
      { change (owned (Some g2)) with ((g_self g2, GZ_STATE_SIZE) :: gz_owned dblocks iblocks g2).
        cbn [fp_of map fst snd]. left. rewrite <- Hfile2. reflexivity. }
      assert (MUo3 : munch ((lo, bv_unsigned (wz (bv_unsigned sp + -80))) :: fp_of addr (owned (Some g2))) m2 m3).
      { eapply munch_weaken; [| exact MU3]. intros x Hx. cbn [outside] in Hx. destruct Hx as [_ Ho].
        pose proof (outside_mem _ _ _ _ Hin_b Ho) as O1. cbn [outside]. split; [lia| exact I]. }
      destruct (Lown c s' m2 m3 (owned (Some g2)) (wz (bv_unsigned sp + -80)) tp lo Henv2 MUo3 WM3 MI3) as [Henv3 Hfr3].
      assert (Hfr13 : frame c s s' m m3 sp ERRNO_IV).
      { exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr12 (Lmono _ _ _ _ _ sp _ [] ERRNO_IV Hfr3 ltac:(rewrite Esp; lia)
                                               (fun _ _ => I))). }
      apply (implMA_ret_evt RT AF nstep _ _ _ Σ' (fun _ => True) (cfg_model cf') _
               (gv_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g (addr (g_self g)) (g3, false) s')
               c4 mat_stable_true HA4).
      * intros ms <-.
        apply (gv_exit g (addr (g_self g)) (g3, false) Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s' m m3 lo
                 r0 w0 w1 w2 x0 x1 b0 b1 b2' b3' b4' b5' b6' b7' x2 x3 x4 x5 x6 x7 w3 w4 w5 w6 F2 fc2 j0 Henv0 Henv3 Htp
                 Hlive2 Hcl2 Hcf2 Hbd2 Hfr13 FR3 ART3 MI3 ST3); [| exact Hfc2| lia| exact Hsp63].
        unfold gv_R. cbn [fst snd]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hf3|].
        split; [exact Hfresh2|]. split; [exact Hmsg2|]. split; [exact Hout2|].
        split.
        { split; [exact Emd2|]. split; [exact Efd2|].
          split; [intros Hq1 Hq2; split; [intros Hn; exists 0; reflexivity| intros _ Hn; exfalso; apply Hn; exact Hs02]|].
          split; [intros _; exists 0; reflexivity| exact Hsw2]. }
        split; [exact Hused2|]. split; [exact Esz2|]. split; [exact Hxp2|]. split; [exact Hdir2|].
        split; [right; split; [exact Hs02| reflexivity]| exact Hec3].
      * intros c' Hun. destruct (asta_unpin RT Σ' (fun _ => True) (cfg_model cf') _ c' Hun) as [HA' _].
        exists Σ'. split; [exact HA'| split; [exact Hfr'|]].
        split; [cbn [fst]; exact Hcr'|].
        split; [exact Hsp0'| split; [exact Hvsh'| split; [exact Hlv'| exact Hlk']]].
Qed.

End Vacate.

