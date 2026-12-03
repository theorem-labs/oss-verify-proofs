(* SPDX-License-Identifier: MIT *)
(** * GzAH.HarnessEpiP — the epilogue's head on gzio_fuzzer's PATCHED ASan harness (projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessEpi's first two calls on the patched harness)

    From the loop's exit (0x87248): the handle from s10 and gzclose called ([hwp_exit_call]); from gzclose's return
    (0x87250): the name's address (f + 32, loaded from sp1 + 48) and remove called ([hwp_ec_ret]).  The rest, from
    remove's return (0x87258: the mode cell's two __asan_allocas_unpoison calls, the fake frame's release, the
    registers' restore), needs the ART stage's alloca contracts; it is a section hypothesis of the A-level head, with
    harness patch 05's early return (a refused mkstemp enters the same tail at 0x8727c) as its second half
    ([epi_tailA_e]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit
  R_cache_defs R_isPoisoned R_glue_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzClose GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import KitA ImplMA GzContractsA WalkA GzLibContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAW Require Import GzCreditA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAS Require Import GzCloseContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAH Require Import HarnessA HarnessProP HarnessDefsP HarnessPreP HarnessAfterP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

Definition HW_GZCLOSE : Z := 0xaedec.   (* gzclose *)
Definition HW_REMOVE : Z := 0xbb880.    (* musl's remove *)
Definition HW_RA_EC : Z := 0x87324.     (* after gzclose *)
Definition HW_RA_ER : Z := 0x8732c.     (* after remove *)

(** The loop's exit: the handle from s10, gzclose(file). *)
Lemma hwp_exit_call : forall (usp sp1 file : Z)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  evt asegs (eq (entry_st (wz HW_RA_EC) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) a1 a2 a3 a4 a5 a6 a7
                   s2 s3 s4 s5 s6 s7 s8 s9 (wz file) (wz 2147450880) t3 t4 t5 t6 F fc HW_GZCLOSE m))
    (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 (wz file) (wz 2147450880) t3 t4 t5 t6)
        F (wz loopP_exit) fc None m (seg_rom asegs)).
Proof.
  intros until m.
  unfold entry_st, loopP_exit, HW_RA_EC, HW_GZCLOSE.
  zstep. zstep. apply evt_done. reflexivity.
Qed.

(** gzclose's return: remove(f + 32), the name's address from sp1 + 48. *)
Lemma hwp_ec_ret : forall (usp sp1 f : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  sp1 mod 32 = 0 -> 0x7fff7f800000 <= sp1 -> sp1 + 136 <= usp -> usp < 2 ^ 47 ->
  rw_cells asegs m (sp1 + 48) [C8 (wz (f + 32))] ->
  evt asegs (eq (entry_st (wz HW_RA_ER) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (f + 32)) a1 a2 a3 a4 a5 a6
                   a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 (wz 2147450880) t3 t4 t5 t6 F fc HW_REMOVE m))
    (MS (mkR (wz HW_RA_EC) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 (wz 2147450880) t3 t4 t5 t6)
        F (ret_pc (wz HW_RA_EC)) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros Hs32 Hsl Hsu Hu47 H48.
  replace (ret_pc (wz HW_RA_EC)) with (wz HW_RA_EC) by (symmetry; apply ret_pc_even; unfold HW_RA_EC; lia).
  unfold entry_st, HW_RA_EC, HW_RA_ER, HW_REMOVE.
  lstep. zstep. apply evt_done. reflexivity.
Qed.

(** hcellsP_j's frame run: the name's slot at sp1 + 48. *)
Lemma hwa_frame_c48 : forall (m : mem) sp1 f j0 j1 j2 (c80 : cell),
  csize c80 = 8%nat ->
  rw_cells asegs m sp1
    [CB 32 j0; C8 (wz (f + 64)); C8 (wz sp1); C8 (wz (f + 32)); C8 (wz f); C8 (wz f);
     c80; CB 8 j2; CB 32 j1; C8 (wz f)] ->
  rw_cells asegs m (sp1 + 48) [C8 (wz (f + 32))].
Proof.
  intros m sp1 f j0 j1 j2 c80 S80 H.
  pose proof (hwa_frame5_split m sp1 [CB 32 j0; C8 (wz (f + 64))] [C8 (wz (f + 32)); C8 (wz f); C8 (wz f)]
                [CB 32 j1; C8 (wz f)] (C8 (wz sp1)) c80 (CB 8 j2)
                eq_refl eq_refl eq_refl S80 eq_refl H) as (_ & _ & FB & _ & _ & _).
  apply (proj1 (rw_cells_app m _ [C8 (wz (f + 32))] [C8 (wz f); C8 (wz f)])) in FB as [F48 _].
  exact F48.
Qed.

(** The harness's cells survive any change that keeps the stack from the VLA up, the fake frame below its last 8
    bytes and the fake frame's shadow, and leaves musl's errno a cell. *)
Lemma hwa_cells_agree : forall (m m' : mem) usp sp1 f rsav c80,
  hcellsP_j m usp sp1 f rsav c80 -> csize c80 = 8%nat ->
  agree_on (fun x => sp1 - 96 <= x < usp \/ f <= x < f + 120 \/ f ≫ 3 + 2147450880 <= x < f ≫ 3 + 2147450880 + 16)
    m m' ->
  (exists ve, rw_cells asegs m' D_defs.ERRNO_A [C4 ve]) ->
  sp1 + 136 <= usp - 104 -> hcellsP_j m' usp sp1 f rsav c80.
Proof.
  intros m m' usp sp1 f rsav c80 ((j0 & j1 & j2 & FR) & (vb & VBC & VB) & (jb & JB) & SAV & LEN & HD & NM & SH
    & (jv & VLA) & (je & ERR) & _) S80 AG ENO H1.
  split; [exists j0, j1, j2 | split; [exists vb; split; [| exact VB] | split; [exists jb | split; [| split;
    [exact LEN | split; [| split; [| split; [| split; [exists jv | split; [exists je | exact ENO]]]]]]]]]].
  - apply (rw_cells_agree_nw asegs m m' _ _ FR). apply (agree_sub _ _ m m' AG). intros x Hx.
    cbn [cells_size csize] in Hx. rewrite S80 in Hx. lia.
  - apply (rw_cells_agree_nw asegs m m' _ _ VBC). apply (agree_sub _ _ m m' AG). intros x Hx.
    cbn [cells_size csize] in Hx. lia.
  - apply (rw_cells_agree_nw asegs m m' _ _ JB). apply (agree_sub _ _ m m' AG). intros x Hx.
    cbn [cells_size csize] in Hx. rewrite Nat.add_0_r, Z2Nat.id in Hx by lia. lia.
  - apply (rw_cells_agree_nw asegs m m' _ _ SAV). apply (agree_sub _ _ m m' AG). intros x Hx.
    rewrite hwa_size_map_C8, LEN in Hx. lia.
  - apply (rw_cells_agree_nw asegs m m' _ _ HD). apply (agree_sub _ _ m m' AG). intros x Hx.
    unfold hw_hd in Hx. cbn [cells_size csize Nat.add] in Hx. lia.
  - apply (rw_cells_agree_nw asegs m m' _ _ NM). apply (agree_sub _ _ m m' AG). intros x Hx.
    cbn [cells_size csize Nat.add] in Hx. lia.
  - apply (rw_cells_agree_nw asegs m m' _ _ SH). apply (agree_sub _ _ m m' AG). intros x Hx.
    unfold hw_sh in Hx. cbn [cells_size csize Nat.add] in Hx. lia.
  - apply (rw_cells_agree_nw asegs m m' _ _ VLA). apply (agree_sub _ _ m m' AG). intros x Hx.
    cbn [cells_size csize Nat.add] in Hx. lia.
  - apply (rw_cells_agree_nw asegs m m' _ _ ERR). apply (agree_sub _ _ m m' AG). intros x Hx.
    cbn [cells_size csize Nat.add] in Hx. lia.
Qed.

Section EpiA.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable hops : h_ops (@M St).
Variable gfuel : nat.
Variables (pc_of stack_of : gz_fn -> Z).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Variable hpot : option G -> Z.
Hypothesis GBIND : forall A B (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis Hlaws : env_laws asegs addr env frame client.

Local Notation gzf := (gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation at_file := (GzContracts.at_file asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_file := (GzContracts.res_file asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** The temp file's fd facts, read off any env (projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessEpi's, the instance's env carries them for every fd). *)
Variables (wr_ok rd_eof : St -> Z -> Prop).
Hypothesis L_rd_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> rd_eof s fd.
Hypothesis L_wr_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> wr_ok s fd.

(** The client the harness calls as ([cl_push c (f, 1)]) and its laws (HarnessDefsP): law 8, a call's frame keeps
    the client's own fake frames (below their last 8 bytes: the runtime's flag pointer) and their shadow. *)
Variable cl_push : Cl -> Z * nat -> Cl.
Hypothesis Hpush : cl_push_laws addr env frame client cl_live cl_frames cl_push.
(** The client laws (GzEnvLaws): a call keeps the caller's own memory outside its footprint (musl's errno). *)
Hypothesis CLAWS : client_laws env frame client.

(** The write side's credit terms (GzAW.GzCreditA), which gzclose's credit reads. *)
Variables (crC crK : Z) (crphi : DS -> Z) (crPHI0 : Z).

Hypothesis GZCLOSE : gzclose_stmtAr gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
  env frame cl_live cl_frames rd_eof wr_ok RT nstep fk_of cr_of lv_of crC crK crphi crPHI0.
Hypothesis PC_CLOSE : pc_of FGzclose = HW_GZCLOSE.
Hypothesis CR_CLOSE_A : forall f : option G, gz_room f 0 -> mode_ok f -> api_ok f ->
  cr_close cr_of crC crK crphi crPHI0 f <= hpot f + cr_of FGzclose.

(** remove("gzio.XXXXXX"), its result ignored: musl's remove (uninstrumented: no fake frame, no credit, no chunk)
    by its call_contract_A, projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessEpi's REMOVE on the ASan image (from GzAH/MuslSysA's stretches).  A failed
    rmdir retry writes errno ([ERRNO_IV]). *)
Hypothesis REMOVE : forall (O : list (ptr * Z)) (P : Z),
  call_contract_A addr env frame cl_live cl_frames RT nstep HW_REMOVE 32 0 0 0 O (remove_path gops hops GZIO_NAME)
    ERRNO_IV [] (fun _ => O)
    (fun _ _ m _ a0 _ _ _ _ _ _ _ => a0 = wz P /\ bytes_at asegs m P (gz_bytes (GZIO_NAME ++ [0]))
                                     /\ exists v, rw_cells asegs m D_defs.ERRNO_A [C4 v])
    (fun _ _ _ _ => [])
    (fun _ _ m' _ => exists v, rw_cells asegs m' D_defs.ERRNO_A [C4 v]).

(** The epilogue's head: from the loop's exit, gzclose(file) and remove(name), then the rest [K] from remove's
    return with the handle gone ([owned None = []]), the two calls' frame, the runtime after them. The client [cc]
    is the one the harness calls the gz layer as; it owns the fake frame [f]. *)
Lemma epi_headA : forall (cc : Cl) (s : St) (m : mem) (Σ : rts RT) (lo usp sp1 f file : Z) (fx : option G)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (PMc : Model -> Prop) (cf : config) (B : Type) (K : @M St B) (Q : B -> St -> config -> Prop),
  envA Σ cc s m (owned fx) (wz (sp1 - 96)) tp lo -> In (f, 1%nat) (cl_frames cc) -> 0 <= f ->
  D_defs.ERRNO_A + 4 <= f ->
  gzf s m file fx -> mode_ok fx -> api_ok fx -> gz_room fx 0 ->
  rw_cells asegs m (sp1 + 48) [C8 (wz (f + 32))] -> rw_cells asegs m (f + 32) [CB 12 (gz_bytes (GZIO_NAME ++ [0]))] ->
  (exists v, rw_cells asegs m D_defs.ERRNO_A [C4 v]) -> (forall s0 sp0, client cc s0 sp0 D_defs.ERRNO_A 4) ->
  sp1 mod 32 = 0 -> 0x7fff7f800000 <= sp1 -> sp1 + 136 <= usp -> usp < 2 ^ 47 ->
  lo + stack_of FGzclose <= sp1 - 96 -> lo + RT_STACK <= sp1 - 96 -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  sp1 - 96 <= rt_ceil RT Σ ->
  stk asegs m lo (sp1 - 96) -> ART RT Σ m ->
  (length (rt_frames RT Σ) + fk_of FGzclose <= FRAMES_MAX)%nat -> hpot fx + cr_of FGzclose <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat (lv_of FGzclose) <= LIVE_MAX ->
  frm0 fc -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc
    (eq (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 (wz file) (wz 2147450880) t3 t4 t5 t6)
            F (wz loopP_exit) fc None m (seg_rom asegs))) cf ->
  (forall (st2 : St) (m2 : mem) (Σ2 : rts RT) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
          (F2 : bvmap 5 word) (fc2 : bv 32) (cf2 : config),
     envA Σ2 cc st2 m2 [] (wz (sp1 - 96)) tp lo -> frame cc s st2 m m2 (wz (sp1 - 96)) ERRNO_IV ->
     (exists v, rw_cells asegs m2 D_defs.ERRNO_A [C4 v]) ->
     ART RT Σ2 m2 -> mem_inv asegs m2 -> stk asegs m2 lo (sp1 - 96) -> frm0 fc2 ->
     rt_frames RT Σ2 = rt_frames RT Σ -> rt_credit RT Σ - (hpot fx + cr_of FGzclose) <= rt_credit RT Σ2 ->
     rt_sp0 RT Σ2 = rt_sp0 RT Σ -> rt_vsh RT Σ2 = rt_vsh RT Σ ->
     (length (rt_live RT Σ2) <= length (rt_live RT Σ) + lv_of FGzclose)%nat ->
     ASTA RT Σ2 (fun _ => True)
       (eq (MS (mkR (wz HW_RA_ER) (wz (sp1 - 96)) gp tp t0' t1' t2' (wz usp) (wz sp1) a0' a1' a2' a3' a4' a5' a6' a7'
                    s2 s3 s4 s5 s6 s7 s8 s9 (wz file) (wz 2147450880) t3' t4' t5' t6')
               F2 (ret_pc (wz HW_RA_ER)) fc2 None m2 (seg_rom asegs))) cf2 ->
     implMA asegs node nstep obsF K st2 Q cf2) ->
  implMA asegs node nstep obsF
    (gbind gops (gzclose gops gfuel fx) (fun _ => gbind gops (remove_path gops hops GZIO_NAME) (fun _ => K))) s Q cf.
Proof.
  intros until Q. intros ENV INF FPOS FERR GZF MOK API ROOM C48 NAME (ve & ENO) ERRC S32 SPL SPU U47 LOS LOR LSP CEX STK
    ART0 BFK BCR BLV FRM FDO MST HA HK.
  pose proof (CR_CLOSE_A fx ROOM MOK API) as CC.
  pose proof CLAWS as (_ & L_ckeep & _).
  assert (EU : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (A16 : (sp1 - 96) mod 16 = 0) by (Z.div_mod_to_equations; lia).
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L_trans & L_mono & L_above & _).
  pose proof Hpush as (_ & _ & _ & _ & _ & _ & _ & LFC & _).
  pose proof errno_below as EB.
  pose proof ENV as (E0 & _).
  unfold RT_STACK in LOR.
  (* the exit: the handle, gzclose's entry *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST| exact (asta_pin RT Σ PMc _ cf HA)| |].
  { intros ms <-. apply (hwp_exit_call usp sp1 file). }
  intros c1 Hc1.
  pose proof (GZCLOSE fx file ROOM MOK API) as HC.
  rewrite GBIND.
  eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
  - exact HC.
  - exact ENV.
  - split; [split; [exact GZF | reflexivity] |].
    split; [intros g _ _; exact (L_rd_env _ _ _ _ _ _ _ _ E0)|].
    split; [intros g _ _; exact (L_wr_env _ _ _ _ _ _ _ _ E0)| exists ve; exact ENO].
  - constructor.
  - rewrite EU. lia.
  - rewrite EU. exact A16.
  - exact FRM.
  - exact (pin_fdfs_only PMc (cfg_model cf) FDO).
  - exact (pin_mat_stable PMc (cfg_model cf) MST).
  - exact ART0.
  - split; [rewrite EU; exact STK|]. split; [exact LSP|]. split; [rewrite EU; unfold RT_STACK; lia|].
    split; [rewrite EU; unfold USTACK_TOP; lia|]. rewrite EU. exact A16.
  - rewrite EU. exact CEX.
  - exact BFK.
  - lia.
  - exact BLV.
  - rewrite PC_CLOSE. exact Hc1.
  - intros r s1 cf1 (Σ1 & HA1 & FRS1 & CR1 & SP01 & VS1 & LV1 & _).
    destruct (ASTA_unpack RT Σ1 _ _ cf1 HA1) as (ms1 & (POST1 & RA1) & HA1'). clear HA1.
    destruct POST1 as (t0a & t1a & t2a & a0a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a & F1
                       & fc1 & m1 & -> & FRM1 & ENV1 & FR1 & _ & (_ & _ & NONE1 & (ve1 & ENO1))).
    cbn [ms_mem] in RA1. destruct RA1 as (ART1 & MI1 & STK1). rewrite EU in STK1.
    cbv beta in ENV1. rewrite NONE1 in ENV1.
    change (GzContracts.owned dblocks iblocks None) with (@nil (ptr * Z)) in ENV1.
    (* the handle is gone, so the refund is 0; the cost is within its potential and the table's entry (CR_CLOSE_A) *)
    rewrite NONE1 in CR1. cbn [cr_backo] in CR1.
    (* the name survives gzclose: it is in the fake frame, which cc owns, apart from errno *)
    assert (NAME1 : bytes_at asegs m1 (f + 32) (gz_bytes (GZIO_NAME ++ [0]))).
    { assert (R1 : rw_cells asegs m1 (f + 32) [CB 12 (gz_bytes (GZIO_NAME ++ [0]))]).
      { apply (rw_cells_agree_nw asegs m m1 _ _ NAME). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
        apply (LFC cc s s1 m m1 _ ERRNO_IV f 1%nat x FR1 INF FPOS).
        - left. change (fs_size 1) with 128. lia.
        - apply errno_out. right. lia. }
      pose proof (rw_cells_bytes m1 _ _ R1) as RB. cbn [cells_bytes cbytes] in RB. rewrite app_nil_r in RB.
      exact RB. }
    (* the name's slot survives gzclose: it is above the call's sp *)
    assert (C48_1 : rw_cells asegs m1 (sp1 + 48) [C8 (wz (f + 32))]).
    { apply (rw_cells_agree_nw asegs m m1 _ _ C48). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      apply (L_above cc s s1 m m1 (wz (sp1 - 96)) ERRNO_IV x FR1); [rewrite EU; lia |].
      apply errno_out. right. unfold SEGTOP_A in *. lia. }
    (* gzclose's return: remove's entry *)
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model cf1));
      [exact mat_stable_true| exact (asta_pin RT Σ1 _ _ cf1 HA1')| |].
    { intros ms <-. apply (hwp_ec_ret usp sp1 f); first [exact C48_1 | lia]. }
    intros c2 Hc2. cbv beta. rewrite GBIND.
    eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
    + exact (REMOVE [] (f + 32)).
    + exact ENV1.
    + split; [reflexivity|]. split; [exact NAME1 | exists ve1; exact ENO1].
    + constructor.
    + rewrite EU. lia.
    + rewrite EU. exact A16.
    + exact FRM1.
    + exact (pin_fdfs_only (fun _ => True) (cfg_model cf1) fdfs_only_true).
    + exact (pin_mat_stable (fun _ => True) (cfg_model cf1) mat_stable_true).
    + exact ART1.
    + split; [rewrite EU; exact STK1|]. split; [rewrite SP01; exact LSP|]. split; [rewrite EU; unfold RT_STACK; lia|].
      split; [rewrite EU; unfold USTACK_TOP; lia|]. rewrite EU. exact A16.
    + rewrite EU, (rt_ceil_vsh RT _ _ VS1). exact CEX.
    + rewrite FRS1. lia.
    + lia.
    + lia.
    + exact Hc2.
    + intros rr st2 cf2 (Σ2 & HA2 & FRS2 & CR2 & SP02 & VS2 & LV2 & _).
      destruct (ASTA_unpack RT Σ2 _ _ cf2 HA2) as (ms2 & (POST2 & RA2) & HA2'). clear HA2.
      destruct POST2 as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & F2
                         & fc2 & m2 & -> & FRM2 & ENV2 & FR2 & _ & ENO2).
      cbn [ms_mem] in RA2. destruct RA2 as (ART2 & MI2 & STK2). rewrite EU in STK2.
      cbv beta in ENV2, ENO2.
      apply (HK st2 m2 Σ2 t0b t1b t2b a0b a1b a2b a3b a4b a5b a6b a7b t3b t4b t5b t6b F2 fc2 cf2 ENV2
               (L_trans cc s s1 st2 m m1 m2 _ ERRNO_IV FR1 FR2) ENO2 ART2 MI2 STK2 FRM2).
      * rewrite FRS2. exact FRS1.
      * lia.
      * rewrite SP02. exact SP01.
      * rewrite VS2. exact VS1.
      * lia.
      * exact HA2'.
Qed.

(** ** The epilogue from the loop's exit: the head, then the rest from remove's return *)

Hypothesis CRED : credit_budget fk_of cr_of.
Hypothesis STKB : forall fn, 0 <= stack_of fn /\ stack_of fn + 368 <= FUZZ_STACK_GZ.
Hypothesis LV_CLOSE : (lv_of FGzclose <= 24)%nat.
Hypothesis OWN26 : forall f : option G, (length (owned f) <= 26)%nat.
Hypothesis LAWCL : law_A_cl env cl_live.

Local Notation hpostA := (hpostA addr env frame cl_live cl_frames RT).

(** The rest of the epilogue, from remove's return (0x87258): the mode cell's scope end ([h_vla_close]: two
    __asan_allocas_unpoison calls), the fake frame's release, the registers' restore and the return, as implMA.  Its
    world: the entry's, the frame since the entry, the env at the pushed client with nothing owned, the harness's
    cells (any 8 bytes at +80: the tail does not read it), the runtime with the fake frame still pushed and every
    call's credit spent.  To be proved on the ART stage (the alloca contracts). *)
Definition epi_tailA_n : Prop :=
  forall (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (gp tp : word) (sp1 f : Z) (vsh : list byte)
    (s : St) (m : mem) (Σ : rts RT) (stop : bool) (j80 : list byte)
    (ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s10 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (cf : config),
  envA Σ0 c s0st m00 [] (wz usp) tp lo -> ART RT Σ0 m00 -> frame c s0st s m00 m (wz usp) ERRNO_IV ->
  envA Σ (cl_push c (f, 1%nat)) s m [] (wz (sp1 - 96)) tp lo ->
  hcellsP_j m usp sp1 f (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o) (CB 8 j80) ->
  (sp1 = usp - 256 \/ sp1 = usp - 272) -> sp1 mod 32 = 0 -> usp mod 16 = 0 -> lo + FUZZ_STACK_GZ <= usp ->
  usp + 16 <= USTACK_TOP ->
  0 < f -> f mod 64 = 0 -> f + 128 <= rt_sp0 RT Σ0 - STACK_WIN -> (f + 128 <= 0x7fff7000 \/ 0x10007fff8000 <= f) ->
  ART RT Σ m -> mem_inv asegs m -> stk asegs m lo (sp1 - 96) ->
  rt_frames RT Σ = (f, 1%nat) :: rt_frames RT Σ0 -> rt_sp0 RT Σ = rt_sp0 RT Σ0 -> rt_sp0 RT Σ0 - STACK_WIN <= lo ->
  rt_credit RT Σ0 - FUZZ_CR_GZ <= rt_credit RT Σ -> (length (rt_live RT Σ) <= length (rt_live RT Σ0))%nat ->
  (forall x, f <= x < f + 128 \/ f ≫ 3 + 2147450880 <= x < f ≫ 3 + 2147450880 + 16 ->
     ~ aclient (rt_live RT Σ0) (rt_frames RT Σ0) (sp1 - 96) x) ->
  rt_vsh RT Σ = vsh ++ zrun ((rt_ceil RT Σ0 - sp1) / 8) ++ rt_vsh RT Σ0 -> vsh_okP vsh ->
  usp <= rt_ceil RT Σ0 ->
  frm0 fc ->
  ASTA RT Σ (fun _ => True)
    (eq (MS (mkR (wz HW_RA_ER) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                 s2 (wz (f ≫ 3 + 2147450880)) s4 s5 s6 s7 s8 (wz (if stop then -1 else 0)) s10 (wz 2147450880)
                 t3 t4 t5 t6)
            F (ret_pc (wz HW_RA_ER)) fc None m (seg_rom asegs))) cf ->
  implMA asegs node nstep obsF (gbind gops (h_vla_close hops) (fun _ => gret gops (if stop then -1 else 0))) s
    (hpostA ra0 (wz usp) gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo Σ0) cf.

(** Harness patch 05's early return (mkstemp refused): from the epilogue's tail at 0x8727c (HarnessProP's
    [hwp_mkfail]) with the result 0, before the mode cell's VLA (its slot at sp1 + 128 still 0, so the second
    __asan_allocas_unpoison returns at once), the fake frame's release, the registers' restore and the return, as
    implMA of [ret 0].  Its world: HarnessPreP's after mkstemp (and close) ([hworldA_cl]'s facts, the stack shadow the
    entry's). *)
Definition epi_tailA_e : Prop :=
  forall (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (gp tp : word) (sp1 f : Z)
    (s : St) (m : mem) (Σ : rts RT) (ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s6 s8 s10 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (cf : config),
  envA Σ0 c s0st m00 [] (wz usp) tp lo -> ART RT Σ0 m00 -> frame c s0st s m00 m (wz usp) ERRNO_IV ->
  envA Σ (cl_push c (f, 1%nat)) s m [] (wz sp1) tp lo ->
  hcellsP_cl m usp sp1 f (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o) ->
  (sp1 = usp - 256 \/ sp1 = usp - 272) -> sp1 mod 32 = 0 -> usp mod 16 = 0 -> lo + FUZZ_STACK_GZ <= usp ->
  usp + 16 <= USTACK_TOP ->
  0 < f -> f mod 64 = 0 -> f + 128 <= rt_sp0 RT Σ0 - STACK_WIN -> (f + 128 <= 0x7fff7000 \/ 0x10007fff8000 <= f) ->
  ART RT Σ m -> mem_inv asegs m -> stk asegs m lo sp1 ->
  rt_frames RT Σ = (f, 1%nat) :: rt_frames RT Σ0 -> rt_sp0 RT Σ = rt_sp0 RT Σ0 -> rt_sp0 RT Σ0 - STACK_WIN <= lo ->
  rt_credit RT Σ0 - FUZZ_CR_GZ <= rt_credit RT Σ -> (length (rt_live RT Σ) <= length (rt_live RT Σ0))%nat ->
  (forall x, f <= x < f + 128 \/ f ≫ 3 + 2147450880 <= x < f ≫ 3 + 2147450880 + 16 ->
     ~ aclient (rt_live RT Σ0) (rt_frames RT Σ0) (sp1 - 96) x) ->
  rt_vsh RT Σ = rt_vsh RT Σ0 -> usp <= rt_ceil RT Σ0 ->
  frm0 fc ->
  ASTA RT Σ (fun _ => True)
    (eq (MS (mkR ra (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                 (wz f) (wz (f ≫ 3 + 2147450880)) s4 (wz (-8)) s6 (wz f) s8 (wz 0) s10 (wz 2147450880) t3 t4 t5 t6)
            F (wz HW_EPI_T) fc None m (seg_rom asegs))) cf ->
  implMA asegs node nstep obsF (gret gops 0) s
    (hpostA ra0 (wz usp) gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo Σ0) cf.

(** Both ends of the epilogue: after the operations ([epi_tailA_n]) and after a refused mkstemp ([epi_tailA_e]). *)
Definition epi_tailA : Prop := epi_tailA_n /\ epi_tailA_e.

Hypothesis TAIL : epi_tailA.

(** Harness patch 05's early return, from HarnessPreP's world after a refused mkstemp ([hworldA_cl]):
    [epi_tailA_e]. *)
Lemma epi_earlyA : forall (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (gp tp : word)
    (ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word) (sp1 f : Z) (s : St) (m : mem) (Σ : rts RT)
    (Data : Z) (d : list Z) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s6 s8 s10 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (cf : config),
  hworldA_cl addr env frame client cl_live cl_frames cl_push RT c s0st m00 Σ0 lo usp tp
    (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o) sp1 f s m Σ Data d ->
  frm0 fc ->
  ASTA RT Σ (fun _ => True)
    (eq (MS (mkR ra (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                 (wz f) (wz (f ≫ 3 + 2147450880)) s4 (wz (-8)) s6 (wz f) s8 (wz 0) s10 (wz 2147450880) t3 t4 t5 t6)
            F (wz HW_EPI_T) fc None m (seg_rom asegs))) cf ->
  implMA asegs node nstep obsF (gret gops 0) s
    (hpostA ra0 (wz usp) gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo Σ0) cf.
Proof.
  intros until cf. intros HW FRM HA.
  destruct HW as (E0 & A0 & FR0 & EN & HC & _ & _ & _ & _ & _ & _ & _ & HSP & S32 & U16 & LOU & UT
                  & F0 & F64 & FLO & FHI & AR & MI & STK & FRS & SP0 & CR & LV & LOW & _ & _ & _ & _ & NFA
                  & VSH0 & CEIL0).
  apply (proj2 TAIL c s0st m00 Σ0 lo usp gp tp sp1 f s m Σ ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o
           ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s6 s8 s10 t3 t4 t5 t6 F fc cf
           E0 A0 FR0 EN HC HSP S32 U16 LOU UT F0 F64 FLO FHI AR MI STK FRS SP0 LOW);
    [| exact LV | exact NFA | exact VSH0 | exact CEIL0 | exact FRM | exact HA].
  unfold HARNESS_FRAME_CR, FUZZ_CR_GZ in *. lia.
Qed.

(** A run's gz calls, the harness's own credit included, fit the budget: at most four (gzopen, two operations,
    gzclose). *)
Lemma credit_fs : forall (fs : list gz_fn) (fn : gz_fn), (length fs <= 3)%nat ->
  HARNESS_FRAME_CR + fold_right Z.add 0 (map cr_of fs) + cr_of fn <= FUZZ_CR_GZ.
Proof.
  intros fs fn L. pose proof CRED as (P & BU).
  pose proof (proj2 (P fn)) as Pn.
  destruct fs as [|a [|b [|d [|e fs']]]]; cbn [map fold_right length] in *.
  - pose proof (BU fn fn fn fn). lia.
  - pose proof (BU a fn fn fn). lia.
  - pose proof (BU a b fn fn). lia.
  - pose proof (BU a b d fn). lia.
  - lia.
Qed.

(** The epilogue over the weaker world (HarnessAfterP's [epi_stmtA_j]): the head, then [TAIL]. *)
Theorem epi_j_proof :
  epi_stmtA_j gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
    cl_push RT nstep cr_of hpot.
Proof.
  unfold epi_stmtA_j. intros until cf. intros HW FRM ROOM HI FDO MST HA.
  pose proof HW as (ENV0 & ART0 & FR & ENV & GZF & MOK & API & ((j0 & j1 & j2 & FRC) & REST) & _ & _ & _ & _ & _
                    & _ & _ & HSP & S32 & U16 & LOU & UT & F0 & F64 & FLO & FHI & ARTm & MI & STK & FRS & SP0 & LFS & CR
                    & LV & BSP & BFK & BCR & BLV & _ & NFA & VSA & V12 & CEA & _).
  pose proof REST as (_ & _ & _ & _ & _ & NM & _ & _ & _ & ENO).
  pose proof Hpush as (P_live & P_frames & _ & _ & P_frout & _ & _ & P_keep & P_err).
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L_trans & L_mono & L_above & _).
  pose proof (af_sp0_win RT AF Σ m ARTm) as SPW.
  pose proof (STKB FGzclose) as SK.
  pose proof CRED as (CP & _).
  pose proof (CP FGzclose) as (FKC & _).
  assert (SPB : usp - 272 <= sp1 <= usp - 256) by (destruct HSP; lia).
  assert (LOU' : lo + 0x40000 <= usp) by exact LOU.
  assert (UT' : usp + 16 <= 0x800000000000) by exact UT.
  assert (LOB : 0x7fff7f800000 <= lo) by (pose proof BSP as B; unfold STACK_WIN in B; lia).
  assert (FLO' : f + 128 <= lo) by (pose proof FLO as B; pose proof BSP as B'; lia).
  assert (EU : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  pose proof (hwa_frame_c48 m sp1 f j0 j1 j2 (CB 8 j80) eq_refl FRC) as F48.
  assert (INF : In (f, 1%nat) (cl_frames (cl_push c (f, 1%nat)))) by (rewrite P_frames; left; reflexivity).
  unfold HarnessDefsP.epikP. cbv beta iota.
  eapply epi_headA with (cc := cl_push c (f, 1%nat)) (m := m) (Σ := Σ) (lo := lo) (usp := usp) (sp1 := sp1) (f := f)
    (file := file).
  - exact ENV.
  - exact INF.
  - lia.
  - (* errno lies in the image's statics, below the fake frame *)
    pose proof (af_frames_align RT AF Σ m f 1%nat ARTm ltac:(rewrite FRS; left; reflexivity)) as (_ & SGf0).
    pose proof errno_below as EB0. lia.
  - exact GZF.
  - exact MOK.
  - exact API.
  - exact ROOM.
  - exact F48.
  - exact NM.
  - exact ENO.
  - intros s0' sp0'. exact (P_err (cl_push c (f, 1%nat)) s0' sp0').
  - exact S32.
  - lia.
  - lia.
  - lia.
  - unfold FUZZ_STACK_GZ in SK. lia.
  - unfold RT_STACK. lia.
  - rewrite SP0. exact BSP.
  - rewrite (hw_ceil RT Σ0 Σ sp1 vsh VSA V12 ltac:(lia) ltac:(Z.div_mod_to_equations; lia)). lia.
  - exact STK.
  - exact ARTm.
  - rewrite FRS. cbn [length]. unfold FUZZ_FK_GZ in BFK, FKC. lia.
  - pose proof (credit_fs fs FGzclose ltac:(lia)) as CF. lia.
  - (* the live chunks at gzclose's entry: the client's, live at the entry, and the handle's own (env_A) *)
    pose proof ENV as (_ & _ & _ & _ & _ & LE). rewrite P_live in LE.
    pose proof ENV0 as (E0 & _ & _ & INC0 & _).
    pose proof (NoDup_incl_length (LAWCL _ _ _ _ _ _ _ E0) INC0) as L0.
    pose proof (OWN26 fx) as OW. pose proof LV_CLOSE as LC. unfold FUZZ_LIVE_GZ in BLV. lia.
  - exact FRM.
  - exact FDO.
  - exact MST.
  - exact HA.
  - intros s2 m2 Σ2 t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F2 fc2 cf2 ENV2 FR2 ENO2 ART2 MI2 STK2
      FRM2 FRS2 CR2 SP02 VS2 LV2 HA2.
    (* the frame since the entry, at c *)
    assert (FR2u : frame (cl_push c (f, 1%nat)) s s2 m m2 (wz usp) ERRNO_IV).
    { apply (L_mono _ s s2 m m2 (wz usp) (wz (sp1 - 96)) ERRNO_IV ERRNO_IV FR2); [rewrite EU, EUU; lia | intros x Hx; exact Hx]. }
    pose proof (L_trans c s0st s s2 m00 m m2 (wz usp) ERRNO_IV FR (P_frout c (f, 1%nat) s s2 m m2 (wz usp) ERRNO_IV FR2u))
      as FR'.
    (* errno lies in the image's statics, below the stack, the fake frame and its shadow *)
    pose proof (af_frames_align RT AF Σ m f 1%nat ARTm ltac:(rewrite FRS; left; reflexivity)) as (_ & SGf).
    pose proof errno_below as EB.
    (* the cells: above sp, or in the fake frame and its shadow, which the pushed client owns *)
    assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (SHF : shad (f + fs_size 1) = f ≫ 3 + 2147450880 + 16).
    { change (fs_size 1) with 128. rewrite (shad_add f 128) by (Z.div_mod_to_equations; lia).
      unfold shad, SHB. rewrite E3. reflexivity. }
    assert (CELLS2 : hcellsP_j m2 usp sp1 f (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o)
                       (CB 8 j80)).
    { apply (hwa_cells_agree m m2 usp sp1 f _ _ (conj (ex_intro _ j0 (ex_intro _ j1 (ex_intro _ j2 FRC))) REST) eq_refl);
        [| exact ENO2 | lia].
      intros x [Hx | [Hx | Hx]].
      - apply (L_above _ s s2 m m2 (wz (sp1 - 96)) ERRNO_IV x FR2); [rewrite EU; lia |].
        apply errno_out. right. unfold SEGTOP_A in *. lia.
      - apply (P_keep _ s s2 m m2 _ ERRNO_IV f 1%nat x FR2 INF ltac:(lia)).
        + left. change (fs_size 1) with 128. lia.
        + apply errno_out. right. lia.
      - apply (P_keep _ s s2 m m2 _ ERRNO_IV f 1%nat x FR2 INF ltac:(lia)).
        + right. rewrite SHF. unfold shad, SHB. rewrite E3 in Hx |- *. lia.
        + apply errno_out. right. rewrite E3 in Hx. unfold SEGTOP_A in *. Z.div_mod_to_equations. lia. }
    (* the live chunks: none owned now, so at most the client's, which were live at the entry *)
    assert (LVE : (length (rt_live RT Σ2) <= length (rt_live RT Σ0))%nat).
    { pose proof ENV2 as (_ & _ & _ & _ & _ & L2). rewrite P_live in L2. cbn [length] in L2.
      pose proof ENV0 as (E0 & _ & _ & INC0 & _).
      pose proof (NoDup_incl_length (LAWCL _ _ _ _ _ _ _ E0) INC0) as L0. lia. }
    apply (proj1 TAIL c s0st m00 Σ0 lo usp gp tp sp1 f vsh s2 m2 Σ2 stop j80 ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o
             s10o s11o t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s2v s3v s4v s5v s6v s7v s8v (wz file) t3' t4' t5' t6' F2
             fc2 cf2 ENV0 ART0 FR' ENV2 CELLS2 HSP S32 U16 LOU UT F0 F64 FLO FHI ART2 MI2 STK2).
    + rewrite FRS2. exact FRS.
    + rewrite SP02. exact SP0.
    + exact BSP.
    + pose proof (credit_fs fs FGzclose ltac:(lia)) as CF. lia.
    + exact LVE.
    + exact NFA.
    + rewrite VS2. exact VSA.
    + exact V12.
    + exact CEA.
    + exact FRM2.
    + exact HA2.
Qed.

End EpiA.
