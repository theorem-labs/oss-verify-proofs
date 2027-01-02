(** * MgH.MgMainRead — minigzip's driver reads its input through musl's open (       , 2026-11-03; TL 19:05Z
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
    item 2 (iii)).

    P/Drv_main_B3's [main_read_all] (moved from k1r), over MgMainModel's [read_all_mg]: the driver's
    [open(argv[1], O_RDONLY)] goes straight to musl's open (0x26188): the release links no __wrap_open, and seal is the identity
    ([wrap_open_drv]: MgOpen0's [open_spec0], read as one [NOpen path] node with [dec_open]).  The rest
    of the proof is Drv_main_B3's text; the statement keeps the old 192-byte frame bound (musl's open uses 112 of it), so its users stay. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation Strings.String.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocTree.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZInst ZTarget Target Driver Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Startup_glue.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import InitMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Exit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Startup.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Stdio_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Printf_lib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Printf_stdio_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Zlib_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Driver_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Drv_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Drv_facts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Drv_main_defs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Drv_main_A.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Drv_main_B.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Drv_main_B2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Drv_main_B3.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Drv_sys.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require F_memcpy.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Str_cpy.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require MuslSys.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require MuslSealMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require MgOpen0.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgMainModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation usegs := ImageU.usegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.
Notation pph := Tgt_minigzip_fuzzer_ubsan.M.phdrs.
Ltac rpc := apply ret_pc_even; [lia| reflexivity].

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Lemma implM_unfold__ : forall {St A : Type} (segs : list LinuxProcessSemantics.LinuxProcessSem.MemImageType.Segment)
  (c : @OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.Monad.M St A) (s : St)
  (Q : A -> St -> LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.machine_state -> Prop) ms,
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.Monad.implM segs c s Q ms ->
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.ITree.impl segs (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.Nodes.at_node segs) (c s)
    (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.ITree.epost (fun p => Q (fst p) (snd p))) ms.
Proof. intros St A segs c s Q ms H. exact H. Qed.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].

(* ------------------------------------------------------------------------- *)
(* The driver's open, musl's open directly                                     *)
(* ------------------------------------------------------------------------- *)

(** [dec_open] and [dec_rz fd_ok] accept the same answers: an errno [e] (as [- e]) or an fd. *)
Lemma dec_open_rz : forall rsp a, dec_open rsp = Some a ->
  GzioNodes.dec_rz GzioNodes.fd_ok rsp = Some (match a with SErr e => - e | SVal v => v end).
Proof.
  intros rsp a H. unfold dec_open, dec_plain, GzioNodes.dec_rz, GzioNodes.fd_ok in *.
  destruct rsp as [r ws zs us cs ci]. destruct ws, zs, us, cs, ci; try discriminate H.
  destruct (errno_of r); [injection H as <-; reflexivity|].
  destruct ((3 <=? bv_unsigned r) && (bv_unsigned r <=? 4096)); [injection H as <-; reflexivity| discriminate H].
Qed.

(** Drv_sys' [open_post] with a 192-byte frame (the old wrapper's; musl's open uses 112); the three facts Drv_main_B3 does not read are [True]. *)
Definition open_postW (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (errv : word) (lo : Z) (m : mem) (a : sret) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (MgU.P.Drv_sys.open_ret a) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(bv_unsigned sp - 192, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ rw_cells usegs m' (errno_addr tp) [C4 (MgU.P.Drv_sys.open_errno a errv)]
    /\ True /\ True /\ True
    /\ match a with SVal fd => (3 <= fd <= 4096)%Z | SErr e => (1 <= e <= 4095)%Z end.

(** musl's open(path, O_RDONLY), called by the release driver directly, as the model's [NOpen path] node with [dec_open]. *)
Lemma wrap_open_drv : forall ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 F fc m (path slack : list byte) (P : Z) (errv canary : word) (lo : Z),
  stk usegs m lo (bv_unsigned sp) ->
  bytes_at usegs m P (path ++ Z_to_bv 8 0 :: slack) ->
  ~ In (Z_to_bv 8 0) path ->
  ((- (P + Z.of_nat (length path) + 1)) mod 8 <= Z.of_nat (length slack))%Z ->
  (1 <= P)%Z ->
  rw_cells usegs m (errno_addr tp) [C4 errv] ->
  rw_cells usegs m MgU.GzH.MuslSys.got_ssp [C8 (Z_to_bv 64 MgU.GzH.MuslSys.ssp_guard)] ->
  rw_cells usegs m MgU.GzH.MuslSys.ssp_guard [C8 canary] ->
  mem_inv usegs m ->
  a1 = Z_to_bv 64 0 ->
  (lo <= bv_unsigned sp - 192)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 192 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (P + Z.of_nat (length path) + 1 + Z.of_nat (length slack) <= bv_unsigned sp - 192 \/ bv_unsigned sp <= P)%Z ->
  (P + Z.of_nat (length path) + 1 + Z.of_nat (length slack) <= errno_addr tp \/ errno_addr tp + 4 <= P)%Z ->
  (MgU.GzH.MuslSys.ssp_guard + 8 <= bv_unsigned sp - 192)%Z ->
  (errno_addr tp + 4 <= MgU.GzH.MuslSys.ssp_guard \/ MgU.GzH.MuslSys.ssp_guard + 8 <= errno_addr tp)%Z ->
  (MgU.GzH.MuslSys.got_ssp + 8 <= errno_addr tp \/ errno_addr tp + 4 <= MgU.GzH.MuslSys.got_ssp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl usegs (at_node usegs) (enode (NOpen path) dec_open)
       (epost (open_postW ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 P) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (symaddr Symbols.Ubsan.s_open)) fc None m (seg_rom usegs)).
Proof.
  intros until lo. intros ST STR NONUL PAD P1 ERR GOT SSP MI A1 LO SEP1 SEP2 SEP3 SEP4 SEP5 SEP6 TP.
  (* mgz-w 2026-11-19 (release build; mmap-port note 1005 road (ii)): the driver's jal goes to musl's open
     (0x26188) itself, so this is MgOpen0's open_spec0 on the path's own bytes. open_spec0 uses 112 of the 192
     frame bytes that this statement keeps; its munch fact is widened to 192 below. PAD and P1 are not used. *)
  pose proof (bytes_at_bound _ _ _ _ STR) as AB. rewrite length_app in AB. cbn [length] in AB.
  assert (SRC0 : bytes_at usegs m P (path ++ [Z_to_bv 8 0])).
  { pose proof STR as SRC1. change (path ++ Z_to_bv 8 0 :: slack) with (path ++ ([Z_to_bv 8 0] ++ slack)) in SRC1.
    rewrite app_assoc in SRC1. apply bytes_at_app in SRC1. destruct SRC1 as [SRC1 _]. exact SRC1. }
  assert (UP : bv_unsigned (Z_to_bv 64 P) = P) by (apply unsigned_lit; lia).
  assert (SRC : bytes_at usegs m (bv_unsigned (Z_to_bv 64 P)) (path ++ [Z_to_bv 8 0])) by (rewrite UP; exact SRC0).
  assert (LO' : (lo <= bv_unsigned sp - 112)%Z) by lia.
  assert (SEP1' : (errno_addr tp + 4 <= bv_unsigned sp - 112 \/ bv_unsigned sp <= errno_addr tp)%Z) by lia.
  assert (SEP2' : (bv_unsigned (Z_to_bv 64 P) + Z.of_nat (length path) + 1 <= bv_unsigned sp - 112
                   \/ bv_unsigned sp <= bv_unsigned (Z_to_bv 64 P))%Z) by (rewrite UP; lia).
  assert (SEP3' : (bv_unsigned (Z_to_bv 64 P) + Z.of_nat (length path) + 1 <= errno_addr tp
                   \/ errno_addr tp + 4 <= bv_unsigned (Z_to_bv 64 P))%Z) by (rewrite UP; lia).
  assert (SEP4' : (MgU.GzH.MuslSys.ssp_guard + 8 <= bv_unsigned sp - 112)%Z) by lia.
  pose proof (MgU.MgH.MgOpen0.open_spec0 ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 P) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                s9 s10 s11 t3 t4 t5 t6 F fc m path 0 errv canary lo (or_introl eq_refl) ST SRC NONUL ERR GOT SSP MI A1
                LO' SEP1' SEP2' SEP3' SEP4' SEP5 SEP6 TP) as H.
  unfold MgU.GzH.MuslSys.open_tree in H. rewrite MgU.GzH.MuslSys.open_node_rd in H by reflexivity.
  replace (MgU.GzH.MuslSys.cloexec 0) with false in H by reflexivity.
  apply impl_enode. unfold enode in H. cbn [impl ebind] in H.
  eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp a Hd.
  specialize (Hk rsp). rewrite (dec_open_rz rsp a Hd) in Hk. cbn [ebind] in Hk. rewrite andb_false_r in Hk. cbn [ebind impl epost] in Hk.
  pose proof (dec_plain_Some _ _ _ Hd) as Hr.
  eapply evt_mono; [exact Hk|]. intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6'
                                         & m' & E & MU0 & WM & MI' & ST' & ERR' & RNG).
  assert (MU : munch [(bv_unsigned sp - 192, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m m').
  { unfold munch in MU0 |- *. intros x Hx. apply MU0. cbn [outside] in Hx |- *. destruct Hx as (X1 & X2 & _).
    split; [lia|]. split; [exact X2|exact I]. }
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  destruct a as [e|v]; cbn in Hr.
  - destruct Hr as [_ He].
    unfold MgU.GzH.MuslSys.cret, MgU.GzH.MuslSys.cerrno in E, ERR'. replace (- e <? 0)%Z with true in E, ERR' by (symmetry; apply Z.ltb_lt; lia).
    rewrite Z.opp_involutive in ERR'.
    split; [exact E|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact ST'|].
    split; [exact ERR'|]. split; [exact I|]. split; [exact I|]. split; [exact I| exact He].
  - destruct Hr as (_ & Hok & Hv). cbv beta in Hok. apply andb_prop in Hok as [Hv1 Hv2]. apply Z.leb_le in Hv1, Hv2.
    unfold MgU.GzH.MuslSys.cret, MgU.GzH.MuslSys.cerrno in E, ERR'. replace (v <? 0)%Z with false in E, ERR' by (symmetry; apply Z.ltb_ge; lia).
    split; [exact E|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact ST'|].
    split; [exact ERR'|]. split; [exact I|]. split; [exact I|]. split; [exact I| lia].
Qed.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Section B3.
  Variables (sp0 : word) (argv envp : list (list byte)) (uid : word) (arg0 arg1 : list byte) (TID : Z) (PAD : list byte) (S4 S5 S6 S7 S8 S9 S10 S11 : word).
  Hypothesis VSP : valid_sp sp0.
  Hypothesis CEIL : ceil_ok sp0.
  Hypothesis VARGV : valid_argv argv.
  Hypothesis VENVP : valid_envp envp.
  Hypothesis GEOM : launch_ok run_la sp0 (ed_top run_draw) argv envp run_execfn.
  Hypothesis EARGV : argv = [arg0; arg1].
  Hypothesis HT : 0 < TID < 4194304.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis FREE : rfree_stmt.
  Hypothesis FPR : @fprintf_diag_stmt PState.
  Hypothesis FWX : fwritex_stderr_stmt.
  Hypothesis SWF : stdio_write_flush_stmt.
  Hypothesis FWR : @fwrite_diag_stmt PState.

  Notation usp0 := (bv_unsigned sp0).
  Notation LO' := (LO sp0).
  Notation BASE' := (BASE sp0 argv envp uid TID).
  Notation FRAME' mm := (MFRAME sp0 argv mm PAD S7 S6 S5 S4).
  Notation IMGB := (build_stack_bytes pph sp0 argv envp uid run_hw run_draw).
  Notation RDHEAD' := (RDHEAD sp0 argv envp uid TID PAD S4 S5 S6 S7 S8 S9 S10 S11).
  Notation RDBRK' := (RDBRK sp0 argv envp uid TID PAD S4 S5 S6 S7 S8 S9 S10 S11).
  Notation POSTBODY' := (POSTBODY sp0 argv envp uid TID PAD S4 S5 S6 S7 S8 S9 S10 S11).
  Notation POSTLOOP' := (POSTLOOP sp0 argv envp uid TID PAD S4 S5 S6 S7 S8 S9 S10 S11).

  Notation GST pc x1 t0 t1 t2 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm :=
    (MS (mkR x1 (Z_to_bv 64 (usp0 + -128)) (Z_to_bv 64 (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x568)%Z)) (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 2) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 S8 S9 S10 S11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom usegs)).
  Notation RST pc x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 P1v len fd cap x23 t3 t4 t5 t6 F fc mm :=
    (GST pc x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 P1v) (Z_to_bv 64 len) (Z_to_bv 64 fd) (Z_to_bv 64 cap) (Z_to_bv 64 RSTAGE) x23 t3 t4 t5 t6 F fc mm).

  (** Drv_main_B3's post (its definitions are used as they are; only [main_read_all] is cut there). *)
  Local Notation POSTB := (MgU.P.Drv_main_B3.POSTB sp0 argv envp uid TID PAD S4 S5 S6 S7 S8 S9 S10 S11).

  Lemma main_read_all_mg : forall (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc : bv 32) (mm : mem),
    FRAME' mm -> BASE' mm -> RHEAP (ps_init (reservedZ usegs)) [] mm -> EXTRA mm (ps_init (reservedZ usegs)) ->
    rw_cells usegs mm MgU.MallocP.RMallocRep.RERRNO [C4 (Z_to_bv 64 0)] -> STG mm -> frm0 fc ->
    implM usegs (read_all_mg io raw_malloc raw_free ustage_mg (map bv_unsigned arg1)) (ps_init (reservedZ usegs)) POSTB
      (MS (mkR (Z_to_bv 64 RMAIN_RET) (Z_to_bv 64 (usp0 + -128)) (Z_to_bv 64 (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x568)%Z)) (Z_to_bv 64 RATP) t0 t1 t2
               (Z_to_bv 64 2) (Z_to_bv 64 2) (Z_to_bv 64 2) (Z_to_bv 64 (usp0 + 8)) (Z_to_bv 64 (envp_addr sp0 argv)) a3 a4 a5 a6 a7
               (Z_to_bv 64 RMAIN) (Z_to_bv 64 (envp_addr sp0 argv)) S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
          bvmap_empty (Z_to_bv 64 RP1) fc None mm (seg_rom usegs)).
  Proof.
    intros until mm. intros FR BA HP0 EX ERR SG FRM.
    pose proof (sp_facts sp0 VSP CEIL) as SF. unfold LO in SF. try (pose proof alloc_ceiling_range as CEIL_RANGE). pose proof (IMGB_bound sp0 argv envp uid VSP VARGV VENVP GEOM) as IL. try (pose proof alloc_ceiling_range as CEIL_RANGE).
    pose proof BA as (ST & MI & ES & AUX & SSP & LXS & IMG). unfold LO in ST. unfold MgU.MallocP.RMallocRep.RERRNO in ERR. unfold MFRAME in FR.
    pose proof VARGV as (_ & _ & ARGLEN & NONUL & _).
    unfold RMAIN_RET, RMAIN, RP1.

    destruct (argv_cstring sp0 argv envp uid mm IMG GEOM 1 arg1 ltac:(rewrite EARGV; reflexivity) ltac:(clear -SF; Z.div_mod_to_equations; lia))
      as (P1v & slack1 & HP1 & P1LO & P1HI & STR1 & SLK1). pose proof (str_base_lo sp0 argv envp GEOM) as SBL1. unfold argc, envc in SBL1.
    destruct (stack_pieces sp0 argv envp uid mm IMG GEOM) as (_ & ARGVP & _).
    assert (A1NN : ~ In (Z_to_bv 8 0) arg1) by (rewrite EARGV in NONUL; inversion NONUL as [|? ? ? X]; inversion X; assumption).
    assert (A1LEN : Z.of_nat (length arg1) <= 131071) by (rewrite EARGV in ARGLEN; inversion ARGLEN as [|? ? ? X]; inversion X; assumption).
    assert (STR1' : bytes_at usegs mm P1v (arg1 ++ [Z_to_bv 8 0])).
    { change (arg1 ++ Z_to_bv 8 0 :: slack1) with (arg1 ++ ([Z_to_bv 8 0] ++ slack1)) in STR1. rewrite app_assoc in STR1. apply bytes_at_app in STR1. destruct STR1 as [S1 _]. exact S1. }
    pose proof SSP as [G1 G2]. unfold got_ssp, ssp_guard in G1, G2. cbv delta [MallocRep.wz] in G1, G2.
    unfold read_all_mg. unfold implM. iprefix.
    pose proof (rd_u64s_g usegs mm (usp0 + 8) _ 1 (Z_to_bv 64 P1v) (Z_to_bv 64 (usp0 + 16))
                  ARGVP ltac:(rewrite nth_error_app1 by (rewrite argv_ptrs_length, EARGV; cbn; lia); exact HP1) ltac:(unfold wa; f_equal; lia)) as RD.
    zstep. clear RD. zstep. zstep. zstep.
    remember READ_FUEL as rf eqn:Erf. clear Erf.
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => apply (implM_unfold__ usegs tm (ps_init (reservedZ usegs)) POSTB msx) end.
    replace (map (Z_to_bv 8) (map bv_unsigned arg1)) with arg1 by (symmetry; apply zbytes_map_unsigned').
    eapply implM_bind.
    { eapply implM_of_enode.
      eapply wrap_open_drv with (path := arg1) (slack := slack1) (P := P1v)
        (lo := usp0 - 6144513) (errv := Z_to_bv 64 0) (canary := rr_guard);
        [ rewrite (unsigned_lit (usp0 + -128)) by lia; exact ST
        | exact STR1
        | exact A1NN
        | exact SLK1
        | lia
        | unfold RATP; rewrite (unsigned_lit MgU.MallocP.RMallocRep.RATP) by (unfold MgU.MallocP.RMallocRep.RATP; lia); exact ERR
        | exact G1 | exact G2 | exact MI | reflexivity | ..].
      all: unfold RATP, MgU.GzH.MuslSys.got_ssp, MgU.GzH.MuslSys.ssp_guard, MgU.MallocP.RMallocRep.RATP; rewrite ?(unsigned_lit (symaddr (Symbols.Ubsan.s_builtin_tls + 0xc8)%Z)) by lia; rewrite ?(unsigned_lit (usp0 + -128)) by lia; rewrite ?(unsigned_lit P1v) by lia; cbn [Z.add]; lia. }
    cbv beta. intros r s' ms' [PO ->].
    destruct PO as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 & -> & MUc & WMc & MI1 & ST1 & ERR1 & _ & _ & _ & FDR).
    unfold RATP in MUc, ERR1. rewrite ?(unsigned_lit MgU.MallocP.RMallocRep.RATP) in MUc by (unfold MgU.MallocP.RMallocRep.RATP; lia). rewrite ?(unsigned_lit (usp0 + -128)) in MUc by lia.
    rewrite ?(unsigned_lit (usp0 + -128)) in ST1 by lia. rewrite ?(unsigned_lit MgU.MallocP.RMallocRep.RATP) in ERR1 by (unfold MgU.MallocP.RMallocRep.RATP; lia).
    unfold MgU.MallocP.RMallocRep.RATP in MUc, ERR1. cbn [Z.add] in MUc, ERR1.
    replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_main + 0x40)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_main + 0x40)%Z)) by (symmetry; rpc).
    assert (WOKW : Forall (WOK sp0) [(usp0 + -128 - 192, usp0 + -128); ((symaddr (Symbols.Ubsan.s_builtin_tls + 0x24)%Z), (symaddr (Symbols.Ubsan.s_builtin_tls + 0x24)%Z) + 4)]).
    { unfold WOK, LO, MgU.MallocP.RMallocRep.RERRNO. constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia| constructor]. }
    assert (HP1' : RHEAP (ps_init (reservedZ usegs)) [] m1).
    { eapply (RHEAP_munchW sp0 VSP CEIL); [apply WOK_WOKE; exact WOKW| exact MUc| exact WMc| | exact HP0]. intros iv [<-|[<-|[]]]; cbn [fst snd]; intros; lia. }
    assert (BA1 : BASE' m1) by (eapply (BASE_munch sp0 argv envp uid TID VSP CEIL); [exact BA| apply WOK_WOKE; exact WOKW| exact MUc| exact WMc| exact MI1| unfold LO; exact ST1]).
    assert (EX1 : EXTRA m1 (ps_init (reservedZ usegs))) by (eapply (EXTRA_munch sp0 VSP CEIL); [exact WOKW| exact MUc| exact WMc| reflexivity| exact EX]).
    assert (FR1 : rw_cells usegs m1 (usp0 + -128) [CB 8 PAD; C8 S7; C8 S6; C8 S5; C8 S4; C8 (wz (envp_addr sp0 argv)); C8 (wz MgU.P.Driver_iface.RMAIN); C8 (wz (argc argv)); C8 (wz (usp0 + 8)); C8 (wz MgU.P.Drv_main_defs.RMAIN_RET)]).
    { eapply rw_cells_agree; [eapply agree_on_of_munch; [exact MUc| exact WMc]| exact FR|]. intros a Ha. cbn in Ha |- *. lia. }
    assert (STR2 : bytes_at usegs m1 P1v (arg1 ++ Z_to_bv 8 0 :: slack1)).
    { eapply bytes_at_agree; [eapply agree_on_of_munch; [exact MUc| exact WMc]| exact STR1|]. intros a Ha. cbn in Ha |- *. lia. }
    assert (SG1 : STG m1) by (eapply STG_munch; [exact MUc| exact WMc| intros a Ha; cbn; lia| exact SG]).
    clear MUc WMc BA WOKW HP0 G1 G2 ST MI ES AUX SSP LXS IMG EX FR STR1 STR1' SG.
    pose proof BA1 as (ST & MI & ES & AUX & SSP & LXS & IMG). unfold LO in ST.
    unfold implM. iprefix.
    destruct r as [e|fd]; cbn [MgU.P.Drv_sys.open_ret MgU.P.Drv_sys.open_errno] in *.
    -
      pose proof LXS as (G1 & G2). unfold LX_GOT_STDERR, LX_STDERR_PTR, LX_STDERR_FILE in G1, G2. cbv delta [MallocRep.wz] in G1, G2.
      replace (Z_to_bv 64 (-1)) with (Z_to_bv 64 18446744073709551615) by (apply Z_to_bv_eqm; reflexivity).
      zstep. if_cases K0; zify_cond K0; [| exfalso; revert K0; clear; intros K0; rewrite ?unsigned_lit in K0 by lia; lia]. clear K0.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => apply (implM_unfold__ usegs tm (ps_init (reservedZ usegs)) POSTB msx) end.
      cbn [io_diag io io_S].
      eapply (fprintf_exit sp0 argv envp uid TID S8 S9 S10 S11 VSP CEIL HT FPR FWX SWF (DCannotOpen (map bv_unsigned arg1)));
        [| exact BA1| exact HP1'| exact EX1| exact FRM| intros ms'' AE; apply implM_ret; apply evt_done; exact AE].
      cbn [diag_args]. split; [reflexivity|]. exists slack1. rewrite unsigned_lit by lia.
      rewrite zb_map_unsigned. unfold zlength. rewrite !length_map.
      split; [exact STR2|]. split; [apply map_unsigned_pos; exact A1NN|]. split; [lia|].
      split; [lia|]. split; [right; lia| unfold GLOBALS_TOP; lia].
    -
      zstep. if_cases K0; zify_cond K0; [exfalso; rewrite ?unsigned_lit in K0 by lia; lia|]. clear K0.
      zstep. zstep. zstep. zstep. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => apply (implM_unfold__ usegs tm (ps_init (reservedZ usegs)) POSTB msx) end.
      eapply implM_bind.
      { unfold rmalloc_stmt in MALLOC.
        eapply MALLOC with (lo := usp0 - 6144513) (B := usp0); try reflexivity; unfold RATP; rewrite ?(unsigned_lit MgU.MallocP.RMallocRep.RATP) by (unfold MgU.MallocP.RMallocRep.RATP; lia); rewrite ?(unsigned_lit (usp0 + -128)) by lia;
          unfold MgU.MallocP.RMallocRep.RATP; cbn [Z.add];
          first [ exact HP1' | exact AUX | exact ST | exact ERR1 | exact MI | unfold RMALLOC_STACK; lia | lia ]. }
      cbv beta. intros r s1 ms1 PO.
      destruct PO as (v0 & v1 & v2 & ra0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & m2 & errv2 & -> & MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & RR).
      unfold RATP in ERR2. rewrite ?(unsigned_lit MgU.MallocP.RMallocRep.RATP) in ERR2 by (unfold MgU.MallocP.RMallocRep.RATP; lia). unfold MgU.MallocP.RMallocRep.RATP in ERR2. cbn [Z.add] in ERR2.
      rewrite ?(unsigned_lit (usp0 + -128)) in ST2 by lia. rewrite ?(unsigned_lit (usp0 + -128)) in HPR by lia.
      replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_main + 0x54)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_main + 0x54)%Z)) by (symmetry; rpc).
      assert (FR2 : FRAME' m2) by (unfold MFRAME; eapply rheap_pres_rw_cells; [exact HPR| exact FR1| left; cbn; lia]).
      assert (SG2 : STG m2) by (eapply (STG_heap sp0); [exact HPR| exact SG1]).
      destruct r as [buf|].
      2:{
          destruct RR as [-> HEAP2].
          assert (BA2 : BASE' m2) by (eapply (BASE_heap sp0 argv envp uid TID); [exact BA1| exact HPR| exact MI2| unfold LO; exact ST2| exact AUX2| exact HEAP2]).
          assert (EX2 : EXTRA m2 s1) by (eapply (EXTRA_heap sp0); [exact HPR| exact SOE| exact EX1]).
          clear FR1 ST MI ES AUX SSP LXS IMG ERR1.
          pose proof BA2 as (ST & MI & ES & AUX & SSP & LXS & IMG). unfold LO in ST.
          pose proof LXS as (G1 & G2). unfold LX_GOT_STDERR, LX_STDERR_PTR, LX_STDERR_FILE in G1, G2. cbv delta [MallocRep.wz] in G1, G2.
          unfold implM. iprefix.
          zstep. if_cases K1; zify_cond K1; [| exfalso; rewrite ?unsigned_lit in K1 by lia; lia]. clear K1.
          zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. apply evt_done.
          lazymatch goal with |- impl _ _ (?tm _) _ ?msx => apply (implM_unfold__ usegs tm s1 POSTB msx) end.
          cbn [io_diag io io_S].
          eapply (fwrite_exit sp0 argv envp uid TID S8 S9 S10 S11 VSP CEIL HT FWR);
            [exact BA2| exact HEAP2| exact EX2| intros ms'' AE; apply implM_ret; apply evt_done; exact AE]. }
      destruct RR as (A & junk & -> & BR & HEAP2 & BLK & HEXP).
      specialize (HEXP ltac:(apply raddr_exposed_init; reflexivity)).
      assert (BA2 : BASE' m2) by (eapply (BASE_heap sp0 argv envp uid TID); [exact BA1| exact HPR| exact MI2| unfold LO; exact ST2| exact AUX2| exact HEAP2]).
      assert (EX2 : EXTRA m2 s1) by (eapply (EXTRA_heap sp0); [exact HPR| exact SOE| exact EX1]).
      clear FR1 ST MI ES AUX SSP LXS IMG ERR1 SG1.
      pose proof BA2 as (ST & MI & ES & AUX & SSP & LXS & IMG). unfold LO in ST.
      pose proof BR as (BR1 & BR2 & BR3 & BR4 & BR5).
      unfold implM. iprefix.
      zstep. if_cases K1; zify_cond K1; [exfalso; rewrite ?unsigned_lit in K1 by lia; lia|]. clear K1.

      zstep. zstep. zstep. zstep. zstep. if_true. zstep. zstep. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => apply (implM_unfold__ usegs tm s1 POSTB msx) end.

      destruct rf as [|rf]; [eapply (@implM_bind _ _ _ _ _ _ _ (fun _ _ _ => False)); [cbn [mloop]; apply implM_unr| intros ? ? ? []]|].
      eapply implM_bind.
      { apply implM_loop_S. rewrite read_loop_body_eq. unfold rd_grow_part. cbn [rd_content rd_cap rd_buf zlength length Z.of_nat].
        replace (0 =? 65536) with false by reflexivity. apply implM_retb. cbv beta iota.
        eapply implM_mono.
        - change 0 with (zlength (rd_content (mkRd buf 65536 []))).
          eapply (rd_read sp0 argv envp uid arg0 arg1 TID PAD S4 S5 S6 S7 S8 S9 S10 S11 VSP CEIL VARGV VENVP GEOM EARGV HT FPR FWX SWF fd P1v (mkRd buf 65536 []) s1)
            with (A := A) (DATA := []) (junk := junk) (errv := errv2);
            cbn [rd_content rd_cap rd_buf zlength length Z.of_nat]; first [lia | exact HP1 | reflexivity | exact SG2 | exact FR2 | exact BA2 | exact EX2 | exact ERR2 | exact FRM | idtac].
          split; [exact HEAP2|]. split; [exact HEXP|]. cbn [length Z.of_nat Z.sub].
          split; [replace (Z.to_nat (65536 - 0)) with (Z.to_nat 65536) by reflexivity; apply (proj2 (rw_cells_app _ _ _ [CB 0%nat []] _)); split; [| cbn [cells_size csize Nat.add]; rewrite Z.add_0_r; exact BLK] |].
          + apply rw_cells_CB0. lia.
          + unfold MAX_INPUT. split; [split; [lia| exists 16; split; [lia| reflexivity]]|]. split; [lia| exact BR].
        - intros [st'|[|b c]] s3 ms3 PO; cbn [POSTBODY POSTLOOP] in PO |- *.
          + apply (rd_loop sp0 argv envp uid arg0 arg1 TID PAD S4 S5 S6 S7 S8 S9 S10 S11 VSP CEIL VARGV VENVP GEOM EARGV HT MALLOC FREE FPR FWX SWF FWR rf fd P1v); [lia| exact HP1| exact PO].
          + apply evt_done. exact PO.
          + apply evt_done. exact PO. }
      cbv beta. intros res s2 ms2 PO.
      destruct res as [|b c]; cbn [POSTLOOP] in PO.
      { apply implM_ret. apply evt_done. exact PO. }

      clear dependent m2.
      destruct PO as (x1 & w0 & w1 & w2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & x23 & w3 & w4 & w5 & w6 & F2 & fc2 & m3 & A3 & cap3 & DATA3 & junk3 & errv3
                      & -> & HC3 & BU3 & SG3 & FR3 & BA3 & EX3 & ERR3 & FRM3).
      pose proof BA3 as (ST & MI & ES & AUX & SSP & LXS & IMG). unfold LO in ST. unfold MgU.MallocP.RMallocRep.RERRNO in ERR3. unfold MFRAME in FR3.
      pose proof BU3 as (P3 & HA3 & BLK3 & CAP3 & LEN3 & BRR3).
      pose proof BRR3 as (BQ1 & BQ2 & BQ3 & BQ4 & BQ5).
      unfold implM. iprefix. zstep. zstep. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => apply (implM_unfold__ usegs tm s2 POSTB msx) end.
      eapply implM_bind.
      { eapply implM_of_enode.
        eapply MgU.P.Drv_sys.close_spec with (lo := usp0 - 6144513) (errv := errv3); try reflexivity; unfold RATP; rewrite ?(unsigned_lit MgU.MallocP.RMallocRep.RATP) by (unfold MgU.MallocP.RMallocRep.RATP; lia); rewrite ?(unsigned_lit (usp0 + -128)) by lia;
          unfold MgU.MallocP.RMallocRep.RATP; cbn [Z.add];
          first [ exact ST | exact ERR3 | exact MI | lia ]. }
      cbv beta. intros r3 s3 ms3 [PO ->].
      destruct PO as (y0 & y1 & y2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & m4 & -> & MUc & WMc & MI4 & ST4 & ERR4).
      unfold RATP in MUc, ERR4. rewrite ?(unsigned_lit MgU.MallocP.RMallocRep.RATP) in MUc by (unfold MgU.MallocP.RMallocRep.RATP; lia). rewrite ?(unsigned_lit (usp0 + -128)) in MUc by lia.
      rewrite ?(unsigned_lit (usp0 + -128)) in ST4 by lia. rewrite ?(unsigned_lit MgU.MallocP.RMallocRep.RATP) in ERR4 by (unfold MgU.MallocP.RMallocRep.RATP; lia).
      unfold MgU.MallocP.RMallocRep.RATP in MUc, ERR4. cbn [Z.add] in MUc, ERR4.
      replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_main + 0xfc)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_main + 0xfc)%Z)) by (symmetry; rpc).
      assert (WOKW : Forall (WOK sp0) [(usp0 + -128 - 32, usp0 + -128); ((symaddr (Symbols.Ubsan.s_builtin_tls + 0x24)%Z), (symaddr (Symbols.Ubsan.s_builtin_tls + 0x24)%Z) + 4)]).
      { unfold WOK, LO, MgU.MallocP.RMallocRep.RERRNO. constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia| constructor]. }
      assert (P4 : RHEAP s2 [(b, A3, cap3)] m4).
      { eapply (RHEAP_munchW sp0 VSP CEIL); [apply WOK_WOKE; exact WOKW| exact MUc| exact WMc| | exact P3]. intros iv [<-|[<-|[]]]; cbn [fst snd]; intros; lia. }
      assert (BA4 : BASE' m4) by (eapply (BASE_munch sp0 argv envp uid TID VSP CEIL); [exact BA3| apply WOK_WOKE; exact WOKW| exact MUc| exact WMc| exact MI4| unfold LO; exact ST4]).
      assert (EX4 : EXTRA m4 s2) by (eapply (EXTRA_munch sp0 VSP CEIL); [exact WOKW| exact MUc| exact WMc| reflexivity| exact EX3]).
      assert (FR4 : FRAME' m4) by (unfold MFRAME; eapply (MFRAME_munch sp0 argv VSP CEIL); [apply WOK_WOKE; exact WOKW| exact MUc| exact WMc| exact FR3]).
      assert (BLK4 : rw_cells usegs m4 A3 [CB (length DATA3) DATA3; CB (Z.to_nat (cap3 - Z.of_nat (length DATA3))) junk3]).
      { eapply rw_cells_agree; [eapply agree_on_of_munch; [exact MUc| exact WMc]| exact BLK3|]. intros a Ha. cbn in Ha |- *. lia. }
      apply implM_ret. apply evt_done. cbn [MgU.P.Drv_main_B3.POSTB]. unfold MgU.P.Drv_main_B3.RDONE.
      do 17 eexists. exists F2, fc2, m4, A3, cap3, P1v, fd, DATA3. exists junk3, (MgU.P.Drv_sys.close_errno r3 errv3).
      split; [reflexivity|]. split; [exact HC3|]. split; [| split; [exact FR4| split; [exact BA4| split; [exact EX4| split; [exact ERR4| exact FRM3]]]]].
      split; [exact P4|]. split; [exact HA3|]. split; [exact BLK4|]. split; [exact CAP3|]. split; [exact LEN3| exact BRR3].
  Qed.
End B3.
End WithCeiling0.
