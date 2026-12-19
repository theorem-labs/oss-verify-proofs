(* gzio c3: musl's sn_write (gzio 0x2d7fc) called as vfprintf's final flush, f->write(f, 0, 0), on
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
(* reloc_lits: moved to the unpatched link (inv3) *)
   vsnprintf's FILE: the k = min(c->n, wpos - wbase) buffered bytes go to c->s, c->s += k, c->n -= k, then
   *c->s = 0 and wpos = wbase = buf; it returns 0.  [file_cells_ck] is [file_cells_cs] with the FILE's cookie
   (its first tail word, at 152) apart. *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac ITree Nodes Decode SysStep SFModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Printf_lib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_memcpy.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require F_fwritex.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require F_sn_write.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require F_fwritex_gen.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require F_snsink5.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
(* sb zero, the NUL at c->s: the stored byte, a literal, as a cell *)
Local Ltac cell_of_bytes bs ::=
  lazymatch bs with
  | le8 ?v => constr:(C8 v)
  | le4 ?v => constr:(C4 v)
  | le2 ?v => constr:(C2 v)
  | [?b] => constr:(C1 b)
  | le1 (zxb ?b) => constr:(C1 b)
  | le1 (Z_to_bv 64 0) => constr:(C1 (Z_to_bv 8 0))
  end.

Notation mem := (word -> option byte).

Ltac if_lit :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => let v := eval vm_compute in c in change c with v; cbv iota
  end.
Ltac zs := zstep; try (fix_litstore; mem_after_store_opt).
Lemma le1_zero_f : le1 (Z_to_bv 64 0) = [Z_to_bv 8 0].
Proof. reflexivity. Qed.
Lemma rw_cells_cons1 : forall m A b rest, rw_cells usegs m A [C1 b] -> rw_cells usegs m (A + 1) rest ->
  rw_cells usegs m A (C1 b :: rest).
Proof.
  intros m A b rest H1 H2. apply (proj2 (MgU.P.F_fwritex.rw_cells_app usegs m A [C1 b] rest)). split; [exact H1|].
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat]. exact H2.
Qed.
(* split the NUL's cell off, so the rest's size stays Z.of_nat of a variable for the store tactics' prover *)
Ltac split_nul :=
  match goal with H : rw_cells _ _ ?A (C1 ?b :: ?rest') |- _ =>
    apply (proj1 (MgU.P.F_fwritex.rw_cells_app usegs _ _ [C1 b] rest')) in H;
    let DNUL := fresh "DNUL" in let DREST := fresh "DREST" in destruct H as [DNUL DREST];
    cbn [cells_size csize Nat.add] in DREST; change (Z.of_nat 1) with 1 in DREST end.
Lemma rw_cells_CB0_f : forall m A, 0 <= A -> A <= 2^64 -> rw_cells usegs m A [CB 0 []].
Proof.
  intros m A H0 H1. split; [split|].
  - cbn. split; [reflexivity | exact I].
  - cbn [cells_bytes cbytes app]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - cbn [cells_size csize Nat.add]. split; [lia|]. split; [lia|]. intros i Hi. lia.
Qed.
(* sb zero: the stored byte as a cell *)
Ltac zs0 := zs; try (rewrite le1_zero_f; mem_after_store_opt).

Definition file_cells_ck (closefn seekfn : Z) (flags : word) (wend wpos wbase writefn buf bufsize fd : Z) (mode : word)
    (lbf cookie : Z) (rest : list byte) : list cell :=
  [C4 flags; C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 closefn);
   C8 (Z_to_bv 64 wend); C8 (Z_to_bv 64 wpos); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 wbase); C8 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 writefn); C8 (Z_to_bv 64 seekfn); C8 (Z_to_bv 64 buf); C8 (Z_to_bv 64 bufsize);
   C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 fd); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 mode; C4 (Z_to_bv 64 0xffffffff); C4 (Z_to_bv 64 lbf); C4 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 cookie); CB 72 rest].

Lemma file_cells_ck_of_cs : forall m A closefn seekfn flags wend wpos wbase writefn buf bufsize fd mode lbf cookie rest,
  length rest = 72%nat ->
  rw_cells usegs m A (file_cells_cs closefn seekfn flags wend wpos wbase writefn buf bufsize fd mode lbf (le8 (Z_to_bv 64 cookie) ++ rest)) ->
  rw_cells usegs m A (file_cells_ck closefn seekfn flags wend wpos wbase writefn buf bufsize fd mode lbf cookie rest).
Proof.
  intros until rest. intros L H. eapply MgU.P.F_snsink5.rw_cells_recast5; [exact H | |].
  - cbn. repeat split; try exact I. exact L.
  - cbn [file_cells_cs file_cells_ck cells_bytes cbytes]. rewrite ?app_nil_r, <- ?app_assoc. reflexivity.
Qed.

Lemma file_cells_cs_of_ck : forall m A closefn seekfn flags wend wpos wbase writefn buf bufsize fd mode lbf cookie rest,
  rw_cells usegs m A (file_cells_ck closefn seekfn flags wend wpos wbase writefn buf bufsize fd mode lbf cookie rest) ->
  rw_cells usegs m A (file_cells_cs closefn seekfn flags wend wpos wbase writefn buf bufsize fd mode lbf (le8 (Z_to_bv 64 cookie) ++ rest)).
Proof.
  intros until rest. intros H. pose proof H as H'. destruct H' as [[W _] _].
  eapply MgU.P.F_snsink5.rw_cells_recast5; [exact H | |].
  - assert (LR : length rest = 72%nat) by (cbn [cells_wf file_cells_ck cell_wf] in W; tauto).
    cbn [cells_wf file_cells_cs cell_wf].
    repeat split; try exact I. rewrite length_app, length_le8. lia.
  - cbn [file_cells_cs file_cells_ck cells_bytes cbytes]. rewrite ?app_nil_r, <- ?app_assoc. reflexivity.
Qed.

Definition sn_flush_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (Fp : Z) (flags : word) (wend B : Z) (mode : word) (lbf C : Z) (rest : list byte) (o : list Z) (D N : Z)
    (junkd : list byte) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(lo, bv_unsigned sp); (Fp + 40, Fp + 64); (C, C + 16); (D, D + N + 1)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ rw_cells usegs m' Fp (file_cells_ck 0 0 flags wend B B MgU.P.F_snsink5.SN_WRITE B 80 0 mode lbf C rest)
    /\ rw_cells usegs m' C [C8 (Z_to_bv 64 (D + Z.min N (zlength o))); C8 (Z_to_bv 64 (N - Z.min N (zlength o)))]
    /\ rw_cells usegs m' D [CB (Z.to_nat (Z.min N (zlength o))) (firstn (Z.to_nat (Z.min N (zlength o))) (zb o)); C1 (Z_to_bv 8 0);
                            CB (Z.to_nat (N - Z.min N (zlength o))) (skipn (S (Z.to_nat (Z.min N (zlength o)))) junkd)]
    /\ bytes_at usegs m' B (zb o).

Lemma sn_flush_spec : forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (Fp : Z) (flags : word) (wend B : Z) (mode : word) (lbf C : Z) (rest : list byte) (o : list Z) (D N : Z)
    (junkd : list byte) (lo : Z),
  rw_cells usegs m Fp (file_cells_ck 0 0 flags wend (B + zlength o) B MgU.P.F_snsink5.SN_WRITE B 80 0 mode lbf C rest) ->
  bytes_at usegs m B (zb o) ->
  rw_cells usegs m C [C8 (Z_to_bv 64 D); C8 (Z_to_bv 64 N)] ->
  rw_cells usegs m D [CB (Z.to_nat N + 1) junkd] ->
  (0 <= N) -> (0 <= D) -> (D + N + 1 < 2^63) ->
  stk usegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 64) -> (0 <= lo) -> (bv_unsigned sp < 2^63) ->
  mem_inv usegs m ->
  (* the layout under vsnprintf: the buffer in vfprintf's frame, then vsnprintf's FILE, then its cookie; the
     destination below the stack or above the cookie *)
  (bv_unsigned sp <= B) -> (B + zlength o <= Fp) -> (Fp + 232 <= C) -> (C + 16 < 2^63) ->
  (D + N + 1 <= lo \/ C + 16 <= D) ->
  evt usegs (sn_flush_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp flags wend B mode lbf C rest o D N junkd lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 Fp) (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (symaddr Symbols.Ubsan.s_sn_write)) fc None m (seg_rom usegs)).
Proof.
  intros until lo. intros FC CNT CK DST N0 D0 DHI ST LO LO0 SPHI MI SB BF FtoC CHI SD.
  pose proof (bytes_at_bound _ _ _ _ CNT) as CNTB. rewrite MgU.P.F_snsink5.zb_length5 in CNTB.
  pose proof (munch_refl [(lo, bv_unsigned sp); (Fp + 40, Fp + 64); (C, C + 16); (D, D + N + 1)] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  pose proof (MgU.P.F_snsink5.zb_length5 o) as LZ.
  assert (LJ : length junkd = (Z.to_nat N + 1)%nat) by (destruct DST as [[[W _] _] _]; exact W).
  set (k := Z.min N (zlength o)).
  assert (K0 : 0 <= k <= N) by (unfold k, zlength; lia).
  assert (K1 : k <= zlength o) by (unfold k; lia).
  unfold file_cells_ck in FC. unfold zlength in *.
  carve_frame 64%nat ST.
  (* prologue: the frame, s0 = l, s2 = s, s1 = f *)
  do 8 step. do 3 step.
  (* c = f->cookie; wpos - wbase; c->n; k = min(c->n, wpos - wbase) *)
  do 7 step.
  (* k = 0 or not first, so each arm's two branch cases share one script (applied with all:) *)
  destruct (Z.eq_dec k 0) as [EK0|KNZ].
  - (* k = 0: no copy *)
    if_cases KB; zify_cond KB; rewrite ?land_W64 in KB; rewrite ?Z.mod_small in KB by lia.
    2: step.
    (* s4 = k in both arms *)
    1: (assert (EK : k = N) by (unfold k; lia);
        replace (Z_to_bv 64 N) with (Z_to_bv 64 k) by (rewrite EK; reflexivity)).
    2: (assert (EK : k = Z.of_nat (length o)) by (unfold k; lia);
        replace (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 (B + Z.of_nat (length o))) - bv_unsigned (Z_to_bv 64 B)))
          with (Z_to_bv 64 k) by (rewrite !unsigned_lit by lia; f_equal; lia)).
    all: clear KB.
    (* the destination as the k copied bytes, the NUL's byte, the rest *)
    all: apply (rw_cells_split_CB usegs _ _ [] (Z.to_nat N + 1) junkd [] [Z.to_nat k; 1%nat; (Z.to_nat N - Z.to_nat k)%nat]) in DST;
           [| cbn; lia].
    all: cbn [mk_CB_cells app] in DST.
    all: apply (proj1 (MgU.P.F_fwritex.rw_cells_app usegs _ _ [_] _)) in DST; destruct DST as [DSTa DSTb].
    all: cbn [cells_size csize Nat.add] in DSTb; rewrite Nat.add_0_r in DSTb.
    all: replace (D + Z.of_nat (Z.to_nat k)) with (D + k) in DSTb by lia.
    (* the rest's size as a variable: the store tactics would unfold Nat.sub into its fixpoint *)
    all: remember (Z.to_nat N - Z.to_nat k)%nat as nr eqn:Enr in DSTb.
    all: assert (NRk : Z.of_nat nr = N - k) by (clear - Enr K0; lia).
    (* the NUL's byte and the rest apart: a symbolic cell after another would make the store tactics' size
       Z.pos (Pos.of_succ_nat _), which their prover cannot read *)
    all: apply (proj1 (MgU.P.F_fwritex.rw_cells_app usegs _ _ [_] _)) in DSTb; destruct DSTb as [DSTb1 DSTb2].
    all: cbn [cells_size csize Nat.add] in DSTb2; change (Z.of_nat 1) with 1 in DSTb2.
    all: assert (SBCo : B + Z.of_nat (length o) <= C) by (clear - BF FtoC; lia).
    (* the NUL's byte and the rest, apart from the FILE and the cookie (the store tactics' prover sees only
       facts about the addresses at hand) *)
    all: assert (SDFr : D + k + 1 + Z.of_nat nr <= Fp \/ Fp + 232 <= D + k) by (clear - NRk K0 SD FtoC BF SB LO; lia).
    all: assert (SDCr : D + k + 1 + Z.of_nat nr <= C \/ C + 16 <= D + k) by (clear - NRk K0 SD FtoC BF SB LO; lia).
    (* a0 = c->s; beqz s4 *)
    all: step; step.
    all: if_cases KZ; zify_cond KZ; rewrite ?unsigned_lit in KZ by lia.
    all: try (exfalso; lia).
    all: rewrite EK0, Z.add_0_r in DSTb1, DSTb2, SDFr, SDCr; clear DSTa.
    all: step; if_cases KL; zify_cond KL; [exfalso; rewrite ?land_W64 in KL; rewrite ?unsigned_lit in KL by lia; lia|].
    all: step; step; try if_lit.
    (* *c->s = 0 *)
    all: zs0.
    all: do 13 step.
    all: release_frame FR ST (bv_unsigned sp).
    all: unfold sn_flush_post; apply evt_done.
    all: try change (Z.min N (zlength o)) with k; try change (Z.min N (Z.of_nat (length o))) with k.
    all: repeat (lazymatch goal with |- ex _ => eexists end).
    all: split; [cbv delta [mkR]; reflexivity|].
    all: split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|].
    all: split; [unfold file_cells_ck; eassumption|].
    all: rewrite EK0, Z.add_0_r, Z.sub_0_r.
    all: split; [eassumption|].
    all: split; [|eassumption].
    all: match goal with H1 : rw_cells _ ?mm ?A0 [C1 ?b], H2 : rw_cells _ ?mm (?A0 + 1) ?rest' |- _ =>
           assert (DALL : rw_cells usegs mm A0 ([CB 0 []] ++ C1 b :: rest'))
             by (apply (proj2 (MgU.P.F_fwritex.rw_cells_app usegs _ _ _ _)); split;
                 [ apply rw_cells_CB0_f; lia | cbn [cells_size csize Nat.add]; rewrite Z.add_0_r; exact (rw_cells_cons1 _ _ _ _ H1 H2) ]) end.
    all: eapply MgU.P.F_snsink5.rw_cells_recast5; [exact DALL | |].
    all: [> cbn [cells_wf cell_wf]; rewrite ?length_skipn, ?length_firstn; repeat split; lia
         | cbn [cells_bytes cbytes app]; subst nr; rewrite EK0; change (Z.to_nat 0) with 0%nat;
           change (skipn 0 junkd) with junkd; change (firstn 0 (zb o)) with (@nil byte);
           rewrite ?app_nil_r, ?app_nil_l, ?Nat.sub_0_r;
           rewrite firstn_all2 by (rewrite length_skipn; lia); reflexivity
         | cbn [cells_wf cell_wf]; rewrite ?length_skipn, ?length_firstn; repeat split; lia
         | cbn [cells_bytes cbytes app]; subst nr; rewrite EK0; change (Z.to_nat 0) with 0%nat;
           change (skipn 0 junkd) with junkd; change (firstn 0 (zb o)) with (@nil byte);
           rewrite ?app_nil_r, ?app_nil_l, ?Nat.sub_0_r;
           rewrite firstn_all2 by (rewrite length_skipn; lia); reflexivity ].
  - (* k > 0: memcpy(c->s, wbase, k) *)
    if_cases KB; zify_cond KB; rewrite ?land_W64 in KB; rewrite ?Z.mod_small in KB by lia.
    2: step.
    1: (assert (EK : k = N) by (unfold k; lia);
        replace (Z_to_bv 64 N) with (Z_to_bv 64 k) by (rewrite EK; reflexivity)).
    2: (assert (EK : k = Z.of_nat (length o)) by (unfold k; lia);
        replace (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 (B + Z.of_nat (length o))) - bv_unsigned (Z_to_bv 64 B)))
          with (Z_to_bv 64 k) by (rewrite !unsigned_lit by lia; f_equal; lia)).
    all: clear KB.
    (* the destination as the k copied bytes, the NUL's byte, the rest *)
    all: apply (rw_cells_split_CB usegs _ _ [] (Z.to_nat N + 1) junkd [] [Z.to_nat k; 1%nat; (Z.to_nat N - Z.to_nat k)%nat]) in DST;
           [| cbn; lia].
    all: cbn [mk_CB_cells app] in DST.
    all: apply (proj1 (MgU.P.F_fwritex.rw_cells_app usegs _ _ [_] _)) in DST; destruct DST as [DSTa DSTb].
    all: cbn [cells_size csize Nat.add] in DSTb; rewrite Nat.add_0_r in DSTb.
    all: replace (D + Z.of_nat (Z.to_nat k)) with (D + k) in DSTb by lia.
    (* the rest's size as a variable: the store tactics would unfold Nat.sub into its fixpoint *)
    all: remember (Z.to_nat N - Z.to_nat k)%nat as nr eqn:Enr in DSTb.
    all: assert (NRk : Z.of_nat nr = N - k) by (clear - Enr K0; lia).
    (* the NUL's byte and the rest apart: a symbolic cell after another would make the store tactics' size
       Z.pos (Pos.of_succ_nat _), which their prover cannot read *)
    all: apply (proj1 (MgU.P.F_fwritex.rw_cells_app usegs _ _ [_] _)) in DSTb; destruct DSTb as [DSTb1 DSTb2].
    all: cbn [cells_size csize Nat.add] in DSTb2; change (Z.of_nat 1) with 1 in DSTb2.
    all: assert (SBCo : B + Z.of_nat (length o) <= C) by (clear - BF FtoC; lia).
    (* the NUL's byte and the rest, apart from the FILE and the cookie (the store tactics' prover sees only
       facts about the addresses at hand) *)
    all: assert (SDFr : D + k + 1 + Z.of_nat nr <= Fp \/ Fp + 232 <= D + k) by (clear - NRk K0 SD FtoC BF SB LO; lia).
    all: assert (SDCr : D + k + 1 + Z.of_nat nr <= C \/ C + 16 <= D + k) by (clear - NRk K0 SD FtoC BF SB LO; lia).
    all: step; step.
    all: if_cases KZ; zify_cond KZ; rewrite ?unsigned_lit in KZ by lia.
    all: try (exfalso; lia).
    all: assert (KP : 0 < k) by lia.
    all: pose proof CNT as CNTk.
    all: rewrite <- (firstn_skipn (Z.to_nat k) (zb o)) in CNTk; apply bytes_at_app in CNTk; destruct CNTk as [CNTk _].
    all: step; step.
    all: call MgU.P.F_fwritex_gen.memcpy_callw;
           [ exact CNTk | rewrite length_firstn, LZ; lia | exact DSTa | lia | lia | lia | lia | assumption | ].
    all: do 6 step.
    all: step; if_cases KL; zify_cond KL; [exfalso; rewrite ?land_W64 in KL; lia |].
    all: step; step; try if_lit.
    (* the NUL's address as a variable, for the store tactics' address matching *)
    all: set (Dk := D + k) in *.
    all: zs0.
    all: subst Dk.
    all: do 13 step.
    all: release_frame FR ST (bv_unsigned sp).
    all: unfold sn_flush_post; apply evt_done.
    all: try change (Z.min N (zlength o)) with k; try change (Z.min N (Z.of_nat (length o))) with k.
    all: repeat (lazymatch goal with |- ex _ => eexists end).
    all: split; [cbv delta [mkR]; reflexivity|].
    all: split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|].
    all: split; [unfold file_cells_ck; eassumption|].
    all: split; [lazymatch goal with |- rw_cells _ _ ?Cc _ =>
                   match goal with H : rw_cells _ _ Cc _ |- _ => rewrite ?unsigned_lit in H by lia; exact H end end|].
    all: split; [|eassumption].
    all: match goal with H2 : rw_cells _ ?mm (?A0 + ?kk) [C1 ?b], H3 : rw_cells _ ?mm (?A0 + ?kk + 1) ?rest',
                         H1 : rw_cells _ ?mm ?A0 [CB ?n1 ?l1] |- _ =>
           assert (DALL : rw_cells usegs mm A0 ([CB n1 l1] ++ C1 b :: rest'))
             by (apply (proj2 (MgU.P.F_fwritex.rw_cells_app usegs _ _ _ _)); split; [exact H1|];
                 cbn [cells_size csize Nat.add]; rewrite Nat.add_0_r; replace (A0 + Z.of_nat n1) with (A0 + kk) by lia;
                 exact (rw_cells_cons1 _ _ _ _ H2 H3)) end.
    all: eapply MgU.P.F_snsink5.rw_cells_recast5; [exact DALL | |].
    all: [> cbn [cells_wf cell_wf]; rewrite ?length_skipn, ?length_firstn; repeat split; lia
         | cbn [cells_bytes cbytes app]; subst nr; rewrite ?app_nil_r, skipn_skipn;
           rewrite (@firstn_all2 byte (Z.to_nat N - Z.to_nat k)%nat) by (rewrite length_skipn; lia); reflexivity
         | cbn [cells_wf cell_wf]; rewrite ?length_skipn, ?length_firstn; repeat split; lia
         | cbn [cells_bytes cbytes app]; subst nr; rewrite ?app_nil_r, skipn_skipn;
           rewrite (@firstn_all2 byte (Z.to_nat N - Z.to_nat k)%nat) by (rewrite length_skipn; lia); reflexivity ].
Qed.
