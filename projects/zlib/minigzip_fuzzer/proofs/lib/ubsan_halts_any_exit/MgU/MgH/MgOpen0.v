(** * MgH.MgOpen0 — musl's open at flag word 0 (release build: no __wrap_open) (       , 2026-11-03; TL 19:05Z item 2 (iii)).
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)

    The driver's main opens its input as [open(argv[1], O_RDONLY)]: flag word 0, which GzH/MuslSys'
    [open_words] (the words gzio's gz layer issues) does not list.  [open_spec0] is        's
    [MgU.GzH.MuslSys.open_spec] at [fl = 0]: the same tactic scripts over the one case
    (musl's open ORs in O_LARGEFILE, so the node is [NOpen path]; no O_CLOEXEC, so no fcntl).  The local tactics
    are MuslSys' / MuslSealMg's, copied. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac ITree Nodes SysStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require Import MuslSys.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require Import MuslSealMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Import ITree.Exc.

Local Definition zidle (P : Prop) : Prop := P.
Local Ltac zidle1 H := let T := type of H in change (zidle T) in H.
Local Ltac zidle_nsp H A sp := lazymatch A with context [bv_unsigned sp] => fail | _ => zidle1 H end.
Local Ltac zidle_begin sp n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(bv_unsigned sp - n, bv_unsigned sp)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : ro_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u32arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u64arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : bytes_at segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8ro segs m ?A _ |- _ => zidle_nsp H A sp
    end
  end.
Local Ltac zidle_end MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of MUz with munch _ ?m _ =>
      try unfold zidle in *; transport_after_call segs m mm MUz WMz; clear MUz WMz end end.
Import ListNotations.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Module DJ0.
  Import Ltac2.
  Ltac2 prune_reld () : unit :=
    let bad := SF2.bad_heads () in
    let gv := SF2.vars_of [] (Control.goal ()) in
    SF2.prune_with (fun ty => if SF2.plain_arith false ty then SF2.clean bad ty else SF2.meets (SF2.vars_of [] ty) gv).
  Ltac2 prune_reld1 () : unit := Control.enter prune_reld.
End DJ0.
Local Ltac dj_prune := ltac2:(DJ0.prune_reld1 ()).
Local Ltac dj_one := first [ Zify.zify; xlia zchecker | sf_unhide; dj_prune; Zify.zify; xlia zchecker | tlia ].
Local Ltac tslia ::= first [ exact I | repeat lazymatch goal with |- _ /\ _ => split end; first [ exact I | dj_one ] ].
Open Scope Z_scope.
Open Scope bv_scope.

Local Ltac c8_cb_at FR k :=
  lazymatch type of FR with rw_cells ?segs ?m ?A ?cs =>
    lazymatch eval cbv [cell_at csize Nat.eqb Nat.ltb Nat.leb Nat.sub] in (cell_at cs k) with
    | Some (C8 ?v) =>
        let H := fresh "FRc" in
        pose proof (rw_cells_c8_cb m A cs k v FR eq_refl) as H;
        cbv beta iota zeta delta [cell_upd csize Nat.eqb Nat.sub] in H;
        first [clear FR | rename FR into FRold]; rename H into FR
    end end.

Local Ltac bit_norm :=
  first [ rewrite errno_bit31 by lia
        | lazymatch goal with
          | |- context [Z.land (bv_unsigned (Z_to_bv 64 ?v)) 2147483648] => rewrite (unsigned_lit v) by lia
          | |- context [Z.land (bv_unsigned (Z_to_bv 64 ?v)) 2147483647] => rewrite (unsigned_lit v) by lia
          | |- context [Z.land ?v 2147483648] => rewrite (proj1 (fd_bit31 v ltac:(lia)))
          | |- context [Z.land ?v 2147483647] => rewrite (proj2 (fd_bit31 v ltac:(lia)))
          end ].

Local Ltac go_until pc :=
  repeat (lazymatch goal with
          | |- evt _ _ (MS _ _ (Z_to_bv 64 pc) _ _ _ _) => fail
          | _ => first [ if_true | if_false | step | bit_norm ]
          end).

(** MuslSys' [open_spec] at flag word 0. *)
Lemma open_spec0 : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (path : list byte) (fl : Z) (errv canary : word) (lo : Z),
  In fl [0%Z] ->
  stk rsegs m lo (bv_unsigned sp) ->
  bytes_at rsegs m (bv_unsigned a0) (path ++ [Z_to_bv 8 0]) ->
  ~ In (Z_to_bv 8 0) path ->
  rw_cells rsegs m (errno_addr tp) [C4 errv] ->
  rw_cells rsegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] ->
  rw_cells rsegs m ssp_guard [C8 canary] ->
  mem_inv rsegs m ->
  a1 = Z_to_bv 64 fl ->
  (lo <= bv_unsigned sp - 112)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 112 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (bv_unsigned a0 + Z.of_nat (length path) + 1 <= bv_unsigned sp - 112 \/ bv_unsigned sp <= bv_unsigned a0)%Z ->
  (bv_unsigned a0 + Z.of_nat (length path) + 1 <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned a0)%Z ->
  (ssp_guard + 8 <= bv_unsigned sp - 112)%Z ->
  (errno_addr tp + 4 <= ssp_guard \/ ssp_guard + 8 <= errno_addr tp)%Z ->
  (got_ssp + 8 <= errno_addr tp \/ errno_addr tp + 4 <= got_ssp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl rsegs (at_node rsegs) (open_tree path fl)
       (epost (open_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (symaddr Symbols.Ubsan.s_open)) fc None m (seg_rom rsegs)).
Proof.
  intros until lo. intros Hfl ST SRC NUL ERR GOT SSP MI -> LO SEP1 SEP2 SEP3 SEP4 SEP5 SEP6 TP.
  unfold got_ssp, ssp_guard in *.
  pose proof (munch_refl [(bv_unsigned sp - 112, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl rsegs m) as WM.
  pose proof (bytes_at_bound _ _ _ _ SRC) as BP. rewrite length_app in BP. cbn [length] in BP.
  (* mgz-w (2026-11-19, the c0dd model): at_node (NOpen path) also asks the path's end below TASK_SIZE; it follows
     from MI and SRC by Lib/Mem's bytes_at_below, and at_node_solve closes it by lia (GzH/MuslSys' open_spec, the
     same lines) *)
  pose proof (bytes_at_below rsegs m (bv_unsigned a0) (path ++ [Z_to_bv 8 0]) MI SRC
                ltac:(intro E; apply app_eq_nil in E; destruct E as [_ E]; discriminate E)) as BT.
  rewrite length_app in BT. cbn [length] in BT. unfold UTOP in BT.
  unfold open_tree.
  cbn [In] in Hfl.
  repeat destruct Hfl as [<- | Hfl]; [ .. | contradiction ].
  all: first [ rewrite open_node_rd by reflexivity | rewrite open_node_wr by reflexivity ].
  all: apply impl_ebind_enode.
  all: carve_frame 96%nat ST.
  all: zidle_begin sp 96%Z MUz WMz.
  all: do 9 step.
  all: zidle_end MUz WMz.
  all: repeat (first [if_true | if_false | step]).
  all: try ((let symaddr_p1 := constr:(symaddr (Symbols.Ubsan.s_open + 0x5c)%Z) in lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 symaddr_p1) _ _ _ _) => c8_cb_at FR 48%nat end)).
  all: repeat (first [if_true | if_false | step]).
  all: step_ecall.
  all: split; [at_node_solve|].
  all: intros rsp v Hdec; apply dec_rz_Some in Hdec as [(e & -> & -> & He) | (-> & Hok & Hz)].
  (* an errno: no fcntl *)
  1:
    replace (0 <=? - e)%Z with false by (symmetry; apply Z.leb_gt; lia); cbn [andb];
    apply impl_ret_ok; unfold efferr, eff0; sys_nret;
    go_until (symaddr Symbols.Ubsan.s___syscall_ret)%Z; rewrite ?sextw_errno by lia;
    call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]; rename PC into ST; rename POST into ERR;
    unfold sysret_val, sysret_errno in *; rewrite errno_of_errno_ret in * by lia;
    go_until 0%Z; release_frame FR ST (bv_unsigned sp);
    unfold open_post, cret, cerrno; replace (- e <? 0)%Z with true by (symmetry; apply Z.ltb_lt; lia);
    rewrite Z.opp_involutive; sys_finish; lia.
  (* an fd *)
  all: unfold fd_ok in Hok; apply andb_prop in Hok as [Hv1 Hv2]; apply Z.leb_le in Hv1, Hv2;
    replace (0 <=? v)%Z with true by (symmetry; apply Z.leb_le; lia); cbn [andb];
    (lazymatch goal with |- context [cloexec ?f] => let b := eval vm_compute in (cloexec f) in change (cloexec f) with b end);
    first [ apply impl_ebind_enode | apply impl_ret_ok ];
    unfold eff0; sys_nret; go_until (symaddr Symbols.Ubsan.s___syscall_ret)%Z.
  all: try ((let symaddr_p2 := constr:(symaddr (Symbols.Ubsan.s_open + 0xb0)%Z) in lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 symaddr_p2) _ _ _ _) =>
         step_ecall; split; [repeat bit_norm; at_node_solve|];
         intros rsp' v' Hdec'; apply dec_rz_Some in Hdec' as [(e' & -> & -> & He') | (-> & Hok' & Hz')];
         [unfold efferr, eff0 | unfold eff0]; apply impl_ret_ok; sys_nret; go_until (symaddr Symbols.Ubsan.s___syscall_ret)%Z end)).
  all: rewrite ?sextw_small by lia;
    call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]; rename PC into ST; rename POST into ERR;
    unfold sysret_val, sysret_errno in *; rewrite errno_of_lit in * by lia;
    go_until 0%Z; rewrite ?sextw_small by lia; release_frame FR ST (bv_unsigned sp);
    unfold open_post, cret, cerrno; replace (v <? 0)%Z with false by (symmetry; apply Z.ltb_ge; lia);
    sys_finish; lia.
Qed.

(* mgz-w 2026-11-19 (release build, zlib 1.4 + #1390; mmap-port note 1005 road (i)): the __wrap_open lemma at
   flag word 0 is removed. The release minigzip links no __wrap_open (its link records wrap no open), so the
   driver's open(argv[1], O_RDONLY) is musl's open itself: [open_spec0] above, at 0x26188. *)
